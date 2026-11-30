-- Prove2me | Theorems.hex_74.hex_2a.Thm_GlobalTheory_Glob_ExtraTie_om_eq
-- name    : GlobalTheory.Glob.ExtraTie.om_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:57:10.485862+00:00
-- url     : https://prove2.me/theorems/742a8e09-ed3c-5398-9590-b4fd23c810eb
-- title:
--   Extra Tie: om eq
-- statement:
--   The Extra Tie construction uses the om eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/ExistsPowPrincipalFractionalIdeal.lean#L355-L358
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/ExistsPowPrincipalFractionalIdeal.lean#L355-L358

import Mathlib
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_e2.hex_c1.Def_Formalism_LocalRingCardinality_DataForms
import Definitions.hex_0e.hex_78.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaTaylorCoeffAlgebraicAndConjugate
import Definitions.hex_a7.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTwoTorsionCMPointAllConjugates
import Definitions.hex_68.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaComplexConjugationCompatible
import Definitions.hex_af.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjugateCurveDatumLatticeIsCurveLattice
import Definitions.hex_16.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumTranslateConjugateJetBound
import Definitions.hex_33.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeanSquareEvenThetaConjugateLattice
import Definitions.hex_43.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrthonormalRealBasisComplexCoordinates
import Definitions.hex_29.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmFiniteAdeleStrongApproxModAdelicIdeal
import Definitions.hex_8d.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTraceDualFamilyInverseHalfDifferent
import Definitions.hex_ac.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralJAndAlgebraicData
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_8d.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IntegersMemInverseHalfDifferent
import Definitions.hex_ac.hex_72.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsPowPrincipalFractionalIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open GlobalTheory GlobalTheory.Glob
variable (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ)
variable {D cc δ}
variable {LL : Type} [Field LL] [NumberField LL] {ι : LL →+* ℂ}
open GlobalTheory.Glob.ExtraTie
variable {G : GlobalExtra LL D.what₂.Tau} {a : D.what₂.Tau → imM ι} (T : ExtraTie D cc δ ι G a)
include T

theorem GlobalTheory.Glob.ExtraTie.om_eq (τ : D.what₂.Tau) (s : LL →+* ℂ) :
    G.Om τ s = area (lamConj (imM ι) (rhoOf ι s) (lamOf D cc δ)) /
      (Real.pi * ‖rhoOf ι s (a τ)‖ ^ 2) := by sorry
