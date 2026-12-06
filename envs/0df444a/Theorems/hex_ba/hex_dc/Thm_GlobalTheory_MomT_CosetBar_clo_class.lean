-- Prove2me | Theorems.hex_ba.hex_dc.Thm_GlobalTheory_MomT_CosetBar_clo_class
-- name    : GlobalTheory.MomT.CosetBar.clo_class
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:51:59.928593+00:00
-- url     : https://prove2.me/theorems/badc00e1-b406-52d4-82fc-3c092c6790b0
-- title:
--   Coset Bar: clo class
-- statement:
--   The Coset Bar construction uses the clo class property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RelIndexNeZeroOfSmul.lean#L207-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RelIndexNeZeroOfSmul.lean#L207-L247

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_35.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HeisenbergCocycleFormIntegralSelfDualStatement
import Definitions.hex_d8.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexEqOfSelfDualAlternatingStatement
import Definitions.hex_67.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeylHeisenbergOperatorCalculusRationalStatement
import Definitions.hex_3f.hex_30.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PeriodLatticeHalfLatticeInclusionsSplitPrimeStatement
import Definitions.hex_14.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PerLatticeFactsStatement
import Definitions.hex_d0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLiftHalfLatticeRationalStatement
import Definitions.hex_74.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AlgebraicNumbersPadicPlacesFactsStatement
import Definitions.hex_7c.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AddSubgroupRepsExistenceCardSumStatement
import Definitions.hex_63.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ThetaMovedCosetIndicatorVacuumShapeStatement
import Definitions.hex_99.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexNeZeroOfSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
noncomputable section
open GlobalTheory GlobalTheory.MomT GlobalTheory.MomT.CosetBar
variable {X : Fields} (A : Amb X) {a b : ℕ}

theorem GlobalTheory.MomT.CosetBar.clo_class {p : ℕ} [Fact p.Prime] (lam : TaylorLogMetric.Qbar →+* ℂ_[p]) (M : AddSubgroup (HomE X.E a b))
    (hsd : ∀ x, x ∈ M ↔ ∀ y ∈ M, ∃ n : ℤ, imH A x y = n)
    (hadj : ∀ (r : X.E) (x y : HomE X.E a b), imH A (r • x) y = imH A x (star r • y))
    (hq : ∀ y t : HomE X.E a b, brkE A y t ∈ TaylorLogMetric.Qbar)
    {u : X.E} (hu : u * star u = 1) {N₀ N₁ : ℕ} (hpu : ∀ y ∈ M, (p : X.E) • u • y ∈ M) (hN : Nat.Coprime N₁ p) (hd : N₀ ∣ N₁)
    {R : Finset (HomE X.E a b)} (hR : IsReps M (scl ((N₁ : X.E) * u) M) R) {t : HomE X.E a b} (ht : (N₁ : X.E) • t ∈ M)
    {I : Type} (tab : HomE X.E a b → I → ℂ_[p]) (J : HomE X.E a b → I → ℂ_[p])
    (hJ : InIntClosure (M : Set (HomE X.E a b)) (fun x (k : HomE X.E a b × I) =>
      TaylorLogMetric.lamC lam (brkE A (((N₀ : X.E) * u) • k.1) x) * tab x k.2) {k | k.1 ∈ M} fun k => J (((N₀ : X.E) * u) • k.1) k.2)
    {γ : ℂ} (hγ : γ ∈ TaylorLogMetric.Qbar) (hγ1 : ‖TaylorLogMetric.lamC lam (γ * R.card)‖ ≤ 1) (Sup : Set (HomE X.E a b))
    (hSup : ∀ x, (N₁ : X.E) • (x - t) ∈ scl u M → x ∈ Sup) :
    InIntClosure Sup tab Set.univ fun m => ∑ y ∈ R, TaylorLogMetric.lamC lam (γ * brkE A y (-t)) * J y m := by sorry
