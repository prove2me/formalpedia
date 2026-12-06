-- Prove2me | Theorems.hex_5d.hex_0f.Thm_GlobalTheory_KTowerPlane_form_sub_left
-- name    : GlobalTheory.KTowerPlane.form_sub_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:57:38.553182+00:00
-- url     : https://prove2.me/theorems/5d0fadac-5714-5bf5-957c-f403a3b3109b
-- title:
--   KTower Plane: form sub left
-- statement:
--   The KTower Plane construction uses the form sub left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHyperbolicPlaneSplitHermitianLatticeSpace.lean#L39-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHyperbolicPlaneSplitHermitianLatticeSpace.lean#L39-L40

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_b3.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsotropicVectorHermitianRankGeThreeIndefinStatement
import Definitions.hex_f5.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHyperbolicPairSelfDualLatticeIsotropicStatement
import Definitions.hex_96.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrthogonalComplementEmbeddingHyperbolicPaiStatement
import Definitions.hex_42.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLatticeComapMulVecLinOfLeftInverseMatrixStatement
import Definitions.hex_bf.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFractionalIdealLatticeLineCoefficientsStatement
import Definitions.hex_cc.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCartanInvolutionExtendSwappingHyperbolicPaStatement
import Definitions.hex_0a.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCartanInvolutionOfHasHermitianSignatureStatement
import Definitions.hex_60.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasHermitianSignatureComplementHyperbolicPlaneStatement
import Definitions.hex_11.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitPlaceBasisHyperbolicPlaneComplementStatement
import Definitions.hex_61.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHyperbolicPlaneSplitHermitianLatticeSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU
noncomputable section
open GlobalTheory GlobalTheory.KTowerPlane
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.KTowerPlane.form_sub_left {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (a b c : Fin n → E) :
    form σ J (a - b) c = form σ J a c - form σ J b c := by sorry
