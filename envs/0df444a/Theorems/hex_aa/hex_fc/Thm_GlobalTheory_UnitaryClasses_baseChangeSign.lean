-- Prove2me | Theorems.hex_aa.hex_fc.Thm_GlobalTheory_UnitaryClasses_baseChangeSign
-- name    : GlobalTheory.UnitaryClasses.baseChangeSign
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:18:28.909225+00:00
-- url     : https://prove2.me/theorems/aafcd274-40ed-522c-8ca2-fef221caeccf
-- title:
--   Unitary Classes: base Change Sign
-- statement:
--   The Unitary Classes construction uses the base Change Sign property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/IsobaricBaseChange/IntegralCoefficientBaseChange/UnitaryBaseChangeCharacters/UnitaryBaseChangeLinks/UnitaryConjugacySignProduct.lean#L38-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/IsobaricBaseChange/IntegralCoefficientBaseChange/UnitaryBaseChangeCharacters/UnitaryBaseChangeLinks/UnitaryConjugacySignProduct.lean#L38-L38

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_b6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CTUnitsLeft
import Definitions.hex_64.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjGLOfCharpolyEqOfSeparableStatement
import Definitions.hex_f5.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGLCharpolyEqStatement
import Definitions.hex_3d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryConjIffExistsCentralizerNormStatement
import Definitions.hex_f6.hex_b7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLinks_NonsplitPlaceNormCentraliserStatement
import Definitions.hex_d4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinprodNonsplitSignTotallyPositiveEqOneStatement
import Definitions.hex_6c.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramDetHermitianTotallyPositiveStatement
import Definitions.hex_d1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SesquilinearDetOrdSignOnKernelConjGLStatement
import Definitions.hex_42.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramKernelSignNonsplitBaseChangeEqStatement
import Definitions.hex_fc.hex_5d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLinks_HermitianLocalDataAlmostAllStatement
import Definitions.hex_66.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LandherrStandardDefiniteHermitianCmFieldStatement
import Definitions.hex_60.hex_77.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLinks_UnitaryConjugacySignProduct
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_35.hex_3a.Thm_GlobalTheory_UTr_IsCyc_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.UnitaryClasses
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.UnitaryClasses.baseChangeSign : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Unr E → ∀ (w : Pl E), ¬ IsSplitAt w → ∀ (n : ℕ) (H A : Matrix (Fin n) (Fin n) E), (-1 : ℂ) ^ ordL (gramOn (cj w) (H.map (algebraMap E (w.adicCompletion E))) (LinearMap.ker (Matrix.toLin' (A.map (algebraMap E (w.adicCompletion E)))))).det = (-1) ^ ordL (algebraMap E (w.adicCompletion E) (gramOn (IsCMField.complexConj E).toRingEquiv.toRingHom H (LinearMap.ker (Matrix.toLin' A))).det) := by sorry
