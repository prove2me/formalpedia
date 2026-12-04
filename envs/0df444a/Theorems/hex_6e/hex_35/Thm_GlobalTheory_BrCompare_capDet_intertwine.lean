-- Prove2me | Theorems.hex_6e.hex_35.Thm_GlobalTheory_BrCompare_capDet_intertwine
-- name    : GlobalTheory.BrCompare.capDet_intertwine
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T13:33:58.798049+00:00
-- url     : https://prove2.me/theorems/6e35852a-ede8-5aa9-8e03-c42440c30372
-- title:
--   Br Compare: cap Det intertwine
-- statement:
--   The Br Compare construction uses the cap Det intertwine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CapelliDeterminantFirstRowsMemBmW.lean#L77-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CapelliDeterminantFirstRowsMemBmW.lean#L77-L92

import Mathlib
import Definitions.hex_9f.hex_91.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_BranchMap
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_13.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_TracePowApply
import Definitions.hex_b4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SplitLastBlockActX
import Definitions.hex_74.hex_15.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ZetaPhiBranchOperator
import Definitions.hex_95.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapelliDeterminantFirstRowsMemBmW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BranchingDeterminantCap Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.Mem.Gelf GlobalTheory.Mem.GelfCheck
noncomputable section
open GlobalTheory GlobalTheory.BrCompare
variable {K : Type} [Field K]

theorem GlobalTheory.BrCompare.capDet_intertwine {M M' : Type} [AddCommGroup M] [Module K M] [AddCommGroup M'] [Module K M'] {n : ℕ}
    (E : Fin n → Fin n → Module.End K M) (E' : Fin n → Fin n → Module.End K M') (φ : M →ₗ[K] M')
    (h : ∀ i j x, E' i j (φ x) = φ (E i j x)) (u : ℤ) (x : M) : capDet E' u (φ x) = φ (capDet E u x) := by sorry
