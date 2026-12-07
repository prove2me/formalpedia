-- Prove2me | Theorems.hex_90.hex_05.Thm_GlobalTheory_SplitParLeft_det_mem_of_keeps
-- name    : GlobalTheory.SplitParLeft.det_mem_of_keeps
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:55:22.991583+00:00
-- url     : https://prove2.me/theorems/90050f0c-e457-5dd6-b575-d0009a5a5237
-- title:
--   Split Par Left: det mem of keeps
-- statement:
--   The Split Par Left construction uses the det mem of keeps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/VacuumSplitPlaceIndicatorDualPair.lean#L157-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/VacuumSplitPlaceIndicatorDualPair.lean#L157-L197

import Mathlib
import Definitions.hex_3b.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRtensOp
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_9c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromBlocksMem
import Definitions.hex_ab.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsComplementaryAdelicSchwartzRestFunction
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_93.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StarMemAdelicSchwartzSpaceNumberField
import Definitions.hex_cc.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AdelicAdmissibleSmul
import Definitions.hex_b7.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledWeilInertPlaceVacuumEigenfunction
import Definitions.hex_6f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergLatticeSelfDualEveryFinitePlace
import Definitions.hex_ca.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranslationInvariantDoubledFormConjProduct
import Definitions.hex_53.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledSiegelParabolicDiagonalActionIntegral
import Definitions.hex_0b.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComparisonCharacterDetEqOneInertPlace
import Definitions.hex_52.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalThetaIntegralAtInertPlace
import Definitions.hex_d2.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeStableAlmostAllPlacesRight
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_44.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IdeleCharacterEqOneIntegralUnitsUnramifiedAdelic
import Definitions.hex_88.hex_59.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VacuumSplitPlaceIndicatorDualPair
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix GlobalTheory.VacAny
noncomputable section
open GlobalTheory GlobalTheory.SplitParLeft
open GlobalTheory.DblVacLine
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.SplitParLeft.det_mem_of_keeps {n : ℕ} (w : HeightOneSpectrum (𝓞 E)) (L : Submodule (𝓞 E) (Fin n → E)) (hL : L.IsLattice E)
    (T : Matrix (Fin n) (Fin n) (w.adicCompletion E)) (hT : ∀ z ∈ latAt w L, T *ᵥ z ∈ latAt w L) :
    T.det ∈ Formalism.UG.Ov E w := by sorry
