-- Prove2me | Theorems.hex_96.hex_64.Thm_P2M_GroundTheory_ProfCoh_LeibnizPairing_prodLeft___apply_88e94202c28f
-- name    : P2M_GroundTheory_ProfCoh_LeibnizPairing_prodLeft___apply_88e94202c28f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:34:47.584261+00:00
-- url     : https://prove2.me/theorems/96648593-29cf-5ca5-92f0-0d05114ffdab
-- title:
--   P2 M Ground Theory Prof Coh Leibniz Pairing prod Left   apply 88e94202c28f: P2 M Ground Theory Prof Coh Leibniz Pairing prod Left   apply 88e94202c28f
-- statement:
--   The P2 M Ground Theory Prof Coh Leibniz Pairing prod Left   apply 88e94202c28f construction uses the P2 M Ground Theory Prof Coh Leibniz Pairing prod Left   apply 88e94202c28f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/ConeHomotopy.lean#L51-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/ConeHomotopy.lean#L51-L54

import Mathlib
import Definitions.hex_f4.hex_00.Def_GroundTheory_ProfiniteCohomology_RealPlaces_ConeDefs
import Definitions.hex_1d.hex_72.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_ConePairing
import Definitions.hex_f5.hex_67.Def_GroundTheory_ProfiniteCohomology_RealPlaces_ConeHomotopy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits
universe u
variable {k : Type u} [CommRing k]
open GroundTheory.ProfCoh.LeibnizPairing
variable {M₁ M₂ N₁ N₂ P₁ P₂ N : CochainComplex (ModuleCat.{u} k) ℕ}

theorem P2M_GroundTheory_ProfCoh_LeibnizPairing_prodLeft___apply_88e94202c28f (μ₁ : LeibnizPairing M₁ N P₁) (μ₂ : LeibnizPairing M₂ N P₂) {r s n : ℕ}
    (h : r + s = n) (x : (prodComplex M₁ M₂).X r) (y : N.X s) :
    (prodLeft μ₁ μ₂).μ h x y = ((μ₁.μ h x.1 y, μ₂.μ h x.2 y) : P₁.X n × P₂.X n) := by sorry

alias «GroundTheory».«ProfCoh».«LeibnizPairing».«prodLeft_μ_apply» := P2M_GroundTheory_ProfCoh_LeibnizPairing_prodLeft___apply_88e94202c28f
