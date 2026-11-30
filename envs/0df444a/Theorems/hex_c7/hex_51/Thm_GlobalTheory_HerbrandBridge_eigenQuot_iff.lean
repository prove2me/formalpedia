-- Prove2me | Theorems.hex_c7.hex_51.Thm_GlobalTheory_HerbrandBridge_eigenQuot_iff
-- name    : GlobalTheory.HerbrandBridge.eigenQuot_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:44:13.408078+00:00
-- url     : https://prove2.me/theorems/c751ffac-8951-5b8d-ad3e-5d69b55adf27
-- title:
--   Herbrand Bridge: eigen Quot iff
-- statement:
--   The Herbrand Bridge construction uses the eigen Quot iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeDetRelationHerbrandEigenspace.lean#L157-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeDetRelationHerbrandEigenspace.lean#L157-L171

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

theorem GlobalTheory.HerbrandBridge.eigenQuot_iff {w : Valuation C ℝ≥0} {v : AddValuation C (WithTop ℝ)}
    (hv : ∀ x, x ∈ Int0 v ↔ x ∈ w.valuationSubring) (a : S → w.valuationSubring) (N : ℕ)
    (F : Submodule w.valuationSubring (S → Fin N → C)) (hle : F ≤ freeLattice a N)
    (hrange : ∀ y, y ∈ freeLattice a N ↔ ∃ x, evalVec (liftA hv a) N x = y)
    (hmem : ∀ x, x ∈ filPre (liftA hv a) F ↔ evalVec (liftA hv a) N x ∈ F) (s : S)
    (y : Fin N → C) :
    y ∈ eigenQuot (W := fun _ => Fin N → C) F s ↔
      ∃ z ∈ eigQuot (liftA hv a) (filPre (liftA hv a) F) s, (fun i => (z i : C)) = y := by sorry
