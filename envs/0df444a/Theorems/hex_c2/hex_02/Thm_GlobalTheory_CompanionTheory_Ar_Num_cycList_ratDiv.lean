-- Prove2me | Theorems.hex_c2.hex_02.Thm_GlobalTheory_CompanionTheory_Ar_Num_cycList_ratDiv
-- name    : GlobalTheory.CompanionTheory.Ar.Num.cycList_ratDiv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:03:02.229019+00:00
-- url     : https://prove2.me/theorems/c20204ed-b301-5432-82b4-219e3d797658
-- title:
--   Num: cyc List rat Div
-- statement:
--   The Num construction uses the cyc List rat Div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/DivisorCycleSubstitution.lean#L26-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/DivisorCycleSubstitution.lean#L26-L33

import Mathlib
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_48.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairNumSectionCut
import Definitions.hex_ff.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CycleListPermInvariantStatement
import Definitions.hex_e1.hex_49.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_DivisorCycleListAdditiveStatement
import Definitions.hex_f1.hex_22.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_HomogeneousClassSubstitutionStatement
import Definitions.hex_d2.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_DivisorCycleSubstitution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num

theorem GlobalTheory.CompanionTheory.Ar.Num.cycList_ratDiv {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
    (P : Ideal (MRing ι O)) (f g : MRing ι O) (l : List (K → ℤ)) :
    cycList (ratDiv P f g) l = cycList (divCycle P f) l - cycList (divCycle P g) l := by sorry
