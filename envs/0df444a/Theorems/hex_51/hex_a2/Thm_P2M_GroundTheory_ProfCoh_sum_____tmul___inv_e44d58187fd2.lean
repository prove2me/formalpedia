-- Prove2me | Theorems.hex_51.hex_a2.Thm_P2M_GroundTheory_ProfCoh_sum_____tmul___inv_e44d58187fd2
-- name    : P2M_GroundTheory_ProfCoh_sum_____tmul___inv_e44d58187fd2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T09:43:48.548151+00:00
-- url     : https://prove2.me/theorems/51a2c5b2-c209-5056-be68-ee5f3bd4af2e
-- title:
--   P2 M Ground Theory Prof Coh sum     tmul   inv e44d58187fd2: P2 M Ground Theory Prof Coh sum     tmul   inv e44d58187fd2
-- statement:
--   The P2 M Ground Theory Prof Coh sum     tmul   inv e44d58187fd2 construction uses the P2 M Ground Theory Prof Coh sum     tmul   inv e44d58187fd2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/NormHomotopy.lean#L69-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/NormHomotopy.lean#L69-L81

import Mathlib
import Definitions.hex_f4.hex_00.Def_GroundTheory_ProfiniteCohomology_RealPlaces_ConeDefs
import Definitions.hex_4b.hex_fd.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_CupLeibniz
import Definitions.hex_8b.hex_fc.Def_GroundTheory_ProfiniteCohomology_CoinducedModules_Acyclic
import Definitions.hex_cd.hex_73.Def_GroundTheory_ProfiniteCohomology_RealPlaces_NormHomotopy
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
open CategoryTheory MonoidalCategory groupCohomology
universe u
variable {k F : Type u} [CommRing k] [Group F] [Fintype F] {X Y Z : Rep.{u} k F}
  (μ : X ⊗ Y ⟶ Z)

theorem P2M_GroundTheory_ProfCoh_sum_____tmul___inv_e44d58187fd2 (e : X) (b : Y) :
    ∑ a : F, Z.ρ a (μ.hom ((e ⊗ₜ[k] Y.ρ a⁻¹ b : (X ⊗ Y : Rep k F)))) =
      μ.hom ((X.ρ.norm e ⊗ₜ[k] b : (X ⊗ Y : Rep k F))) := by sorry

alias «GroundTheory».«ProfCoh».«sum_ρ_μ_tmul_ρ_inv» := P2M_GroundTheory_ProfCoh_sum_____tmul___inv_e44d58187fd2
