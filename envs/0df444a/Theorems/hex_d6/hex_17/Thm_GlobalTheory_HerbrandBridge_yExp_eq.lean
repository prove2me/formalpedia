-- Prove2me | Theorems.hex_d6.hex_17.Thm_GlobalTheory_HerbrandBridge_yExp_eq
-- name    : GlobalTheory.HerbrandBridge.yExp_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:44:48.556412+00:00
-- url     : https://prove2.me/theorems/d617494e-6deb-5a35-ba3a-695926de1eb9
-- title:
--   Herbrand Bridge: y Exp eq
-- statement:
--   The Herbrand Bridge construction uses the y Exp eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeDetRelationHerbrandEigenspace.lean#L196-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeDetRelationHerbrandEigenspace.lean#L196-L215

import Mathlib
import Definitions.hex_54.hex_27.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuotientEigenDifference
import Definitions.hex_7d.hex_fa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_MultiplicationKernelIdentity
import Definitions.hex_87.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HerbrandQuotientEigenDetStatement
import Definitions.hex_c6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemAddValuationIntegerRingNormalizedIff
import Definitions.hex_90.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemFiltrationPreimageIffEvalMemStatement
import Definitions.hex_cc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemPolynomialEvalFreeLatticeIffExistsEvalStatement
import Definitions.hex_6f.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalQuotientRingVectorAtPointsInjectiveStatement
import Definitions.hex_46.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenSublatticeFreeLatticeIffEvalStatement
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemFiltrationOfComponentsMemEigenSpanStatement
import Definitions.hex_18.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieEigenSublatticeIffEvalFlatStatement
import Definitions.hex_27.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeDetRelationHerbrandEigenspace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal
open GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationKernelIdentity
open GlobalTheory GlobalTheory.HerbrandBridge
open GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference (freeLattice unif IsFiltration filSpace eigenSub eigenQuot lie quotMap addVal
  DetRel IsLatticeBasis HasVal)
variable {C : Type} [Field C] {S : Type} [Fintype S] [DecidableEq S]

theorem GlobalTheory.HerbrandBridge.yExp_eq (w : Valuation C ℝ≥0) (ℓ : C) (h0 : 0 < w ℓ) (h1 : w ℓ < 1)
    (hv : ∀ x, x ∈ Int0 (toAddVal w ℓ h0 h1) ↔ x ∈ w.valuationSubring)
    (a : S → w.valuationSubring) (ha : Function.Injective a) {N : ℕ}
    (F : Submodule (RS (liftA hv a)) (Fin N → RS (liftA hv a))) (G : S → Submodule C (Fin N → C))
    (hrk : ∀ s, eigRank (toAddVal w ℓ h0 h1) (liftA hv a) F s = Module.finrank C (G s)) (τ : S) :
    yExp (toAddVal w ℓ h0 h1) (liftA hv a) F τ =
      ((∑ s ∈ Finset.univ.erase τ, (Module.finrank C (G s) : ℝ) *
        addVal w ℓ ((a τ : C) - (a s : C)) : ℝ) : WithTop ℝ) := by sorry
