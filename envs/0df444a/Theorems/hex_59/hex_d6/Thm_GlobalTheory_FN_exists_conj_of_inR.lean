-- Prove2me | Theorems.hex_59.hex_d6.Thm_GlobalTheory_FN_exists_conj_of_inR
-- name    : GlobalTheory.FN.exists_conj_of_inR
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:11:38.47389+00:00
-- url     : https://prove2.me/theorems/59d6140f-e9b1-5e56-b068-1011e3a1f483
-- title:
--   FN: exists conj of in R
-- statement:
--   The FN construction uses the exists conj of in R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsGaloisConjugateModularFunctionSomeLevel.lean#L18-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsGaloisConjugateModularFunctionSomeLevel.lean#L18-L36

import Mathlib
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_dd.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModularGroupRowVecAndConjRightActions
import Definitions.hex_de.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitZetaAct
import Definitions.hex_65.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspExpansionCoeffConjOfQExpansionConjStatement
import Definitions.hex_e8.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsComplexRingEquivExtendingSubfieldAutStatement
import Definitions.hex_07.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LevelNFunctionGaloisConjQExpansionStatement
import Definitions.hex_c9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGaloisConjugateModularFunctionSomeLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups ModularForm Manifold BigOperators
open GlobalTheory.QFam GlobalTheory.WpFam GlobalTheory.KZ GlobalTheory.FN
open ReciprocityTheory.ChartRestriction.L1 (DD jT IsMF)
open ModularForm (E₄ E₆)
open GlobalTheory GlobalTheory.FN

theorem GlobalTheory.FN.exists_conj_of_inR : ∀ (Ω : Type) [Field Ω] (ε : Ω →+* ℂ) (s : Ω ≃+* Ω) (f : ℍ → ℂ), InR ε.range f → ∃ f' : ℍ → ℂ, InR ε.range f' ∧ ∀ h h' : HahnSeries ℚ Ω, IsExp ε f h → IsExp ε f' h' → ∀ r, h'.coeff r = s (h.coeff r) := by sorry
