-- Prove2me | Theorems.hex_cd.hex_2a.Thm_GlobalTheory_HodgeCoh_omegaPull_id
-- name    : GlobalTheory.HodgeCoh.omegaPull_id
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:35:49.606064+00:00
-- url     : https://prove2.me/theorems/cd2a248c-6b66-5961-8e49-637fd7581be7
-- title:
--   Hodge Coh: omega Pull id
-- statement:
--   The Hodge Coh construction uses the omega Pull id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/OmegaPullId.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/OmegaPullId.lean#L16-L22

import Mathlib
import Definitions.hex_68.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_CoeEqAlgebraMapZeroEquiv
import Definitions.hex_72.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OmegaPullId
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Opposite ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.HodgeCoh
set_option autoImplicit false
open GlobalTheory GlobalTheory.HodgeCoh
open GlobalTheory.CechDR
variable {k : Type} [CommRing k] {X : Scheme.{0}}

theorem GlobalTheory.HodgeCoh.omegaPull_id (s : X ⟶ Sp k) (j : ℕ) :
    omegaPull (f := 𝟙 X) (Category.id_comp s) j =
      (Scheme.Modules.pushforwardId X).inv.app (Omega s j) := by sorry
