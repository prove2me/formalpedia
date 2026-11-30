-- Prove2me | Theorems.hex_61.hex_24.Thm_GlobalTheory_HerbrandBridge_span_eq_of_basis
-- name    : GlobalTheory.HerbrandBridge.span_eq_of_basis
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:44:37.498923+00:00
-- url     : https://prove2.me/theorems/6124ec96-0c29-5227-a46a-e533396a78b8
-- title:
--   Herbrand Bridge: span eq of basis
-- statement:
--   The Herbrand Bridge construction uses the span eq of basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeDetRelationHerbrandEigenspace.lean#L77-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeDetRelationHerbrandEigenspace.lean#L77-L115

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
variable {C : Type} [Field C]

theorem GlobalTheory.HerbrandBridge.span_eq_of_basis {w : Valuation C ℝ≥0} {v : AddValuation C (WithTop ℝ)}
    (hv : ∀ x, x ∈ Int0 v ↔ x ∈ w.valuationSubring) {E E' W : Type} [AddCommGroup E]
    [Module (Int0 v) E] [AddCommGroup E'] [Module (Int0 v) E'] [AddCommGroup W] [Module C W]
    [Module w.valuationSubring W] [IsScalarTower w.valuationSubring C W] {ι : Type} [Fintype ι]
    (M : Submodule (Int0 v) E) (b : Module.Basis ι (Int0 v) M) (π : E' →ₗ[Int0 v] E) (g : E' → W)
    (hadd : ∀ x y, g (x + y) = g x + g y) (hsmul : ∀ (c : Int0 v) x, g (c • x) = (c : C) • g x)
    (hwd : ∀ x x', π x = π x' → g x = g x') (xs : ι → E') (hxs : ∀ i, π (xs i) = b i)
    (X : Submodule w.valuationSubring W) (hX : ∀ y, y ∈ X ↔ ∃ x, π x ∈ M ∧ g x = y) :
    Submodule.span w.valuationSubring (Set.range fun i => g (xs i)) = X := by sorry
