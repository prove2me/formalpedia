-- Prove2me | Theorems.hex_b7.hex_08.Thm_GlobalTheory_UnitaryClasses_companionEll
-- name    : GlobalTheory.UnitaryClasses.companionEll
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:19:30.570938+00:00
-- url     : https://prove2.me/theorems/b708a7ae-77b3-5837-bb18-677d7ab5982c
-- title:
--   Unitary Classes: companion Ell
-- statement:
--   The Unitary Classes construction uses the companion Ell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/IsobaricBaseChange/IntegralCoefficientBaseChange/UnitaryBaseChangeCharacters/UnitaryBaseChangeLinks/UnitaryConjugacySignProduct.lean#L26-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/IsobaricBaseChange/IntegralCoefficientBaseChange/UnitaryBaseChangeCharacters/UnitaryBaseChangeLinks/UnitaryConjugacySignProduct.lean#L26-L26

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
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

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

theorem GlobalTheory.UnitaryClasses.companionEll : ∀ (E : Type) [Field E] [NumberField E] (n : ℕ), ∀ P ∈ Ell E n, ∃ a : GL (Fin n) E, a.val.charpoly = P := by sorry
