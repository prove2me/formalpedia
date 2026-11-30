-- Prove2me | Theorems.hex_97.hex_ee.Thm_Formalism_FourierDecayAlt_P_PBC_GermData_phiRG_bdd
-- name    : Formalism.FourierDecayAlt.P.PBC.GermData.phiRG_bdd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:53:59.516973+00:00
-- url     : https://prove2.me/theorems/97eeb90c-d9de-56aa-9f05-ab1cfc71f983
-- title:
--   Germ Data: phi RG bdd
-- statement:
--   The Germ Data construction uses the phi RG bdd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBCSplit.lean#L97-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBCSplit.lean#L97-L112

import Definitions.hex_a5.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCLim
import Definitions.hex_39.hex_40.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBC
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory
open scoped ComplexConjugate ComplexOrder Matrix
noncomputable section
open Classical
variable {H : Type} {f : ℕ}
variable {Y : Finset H} {U P Q : Fin f → H × ℂ → H × ℂ → ℂ} {hat : Fin f → ℂ → H → H → ℂ}

theorem Formalism.FourierDecayAlt.P.PBC.GermData.phiRG_bdd (hG : GermData Y U P Q hat) (κ : H → H → ℂ) :
    ∃ C : ℝ, ∀ x x' : crystallineComparison.V f, ‖phiRG Y κ U P Q x x'‖ ≤ C := by sorry
