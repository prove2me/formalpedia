-- Prove2me | Theorems.hex_c9.hex_c7.Thm_GlobalTheory_TestLat_SlopeModel_hypotheses_inhabited
-- name    : GlobalTheory.TestLat.SlopeModel.hypotheses_inhabited
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:11:10.201993+00:00
-- url     : https://prove2.me/theorems/c9c7237e-885f-5162-a24b-47ee7e280ed6
-- title:
--   Slope Model: hypotheses inhabited
-- statement:
--   The Slope Model construction uses the hypotheses inhabited property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/CuspidalUnitaryTwists/IsCyclotomicExtensionFourSlopeModelField.lean#L229-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/CuspidalUnitaryTwists/IsCyclotomicExtensionFourSlopeModelField.lean#L229-L267

import Definitions.hex_70.hex_bc.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_SlopeE
import Definitions.hex_98.hex_3b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_11.hex_80.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_IsCyclotomicExtensionFourSlopeModelField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
open scoped Matrix ComplexOrder Kronecker MatrixOrder
noncomputable section
open GlobalTheory GlobalTheory.TestLat GlobalTheory.TestLat.SlopeModel
variable {K : Type} [Field K] [NumberField K] [StarRing K] {ι : Type} [Fintype ι] {n N : ℕ} {C : Type}

theorem GlobalTheory.TestLat.SlopeModel.hypotheses_inhabited (a : ℕ) (ha : 1 ≤ a) (k : ℕ) :
    letI : StarRing K4 := IsCMField.starRing K4
    ∃ (v₀ : InfinitePlace K4) (cE : K4 →+* K4) (emb : Unit → K4 →+* K4) (lam : Unit → DomWeight 2)
      (J : Matrix (Fin 2) (Fin 2) K4) (L : Fin (k + 1) → Submodule (𝓞 K4) (Fin 2 → K4)) (N : ℕ)
      (e : Fin N ≃ Fin (k + 1) × VVIdx lam),
      IsTotallyComplex K4 ∧ Formalism.DivisionValues.IsConjAt v₀ ∧ cE ≠ RingHom.id _ ∧
      (∀ (φ : K4 →+* ℂ) (x : K4), φ (cE x) = starRingEnd ℂ (φ x)) ∧
      (∀ τ x, star (emb τ x) = emb τ (cE x)) ∧ (1 : ℝ) ≤ a ∧ SpreadLe lam a ∧ (lam ()).w 0 - (lam ()).w 1 = a ∧
      (∀ φ : K4 →+* ℂ, (J.map φ).PosDef) ∧ (∀ c, IsSelfDualE cE J (L c)) ∧ 0 < N ∧
      (∃ X, IsMetric ((sumGram lam e (gramK emb J))⁻¹)ᵀ X) ∧ (∃ X, IsMetric (sumGram lam e (gramK emb J)) X) ∧
      (∃ X, IsMetric ((sumGram lam e (gramKd emb J))⁻¹)ᵀ X) ∧ (∃ X, IsMetric (sumGram lam e (gramKd emb J)) X) := by sorry
