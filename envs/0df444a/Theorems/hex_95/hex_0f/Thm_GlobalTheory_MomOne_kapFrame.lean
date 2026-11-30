-- Prove2me | Theorems.hex_95.hex_0f.Thm_GlobalTheory_MomOne_kapFrame
-- name    : GlobalTheory.MomOne.kapFrame
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:01:45.305272+00:00
-- url     : https://prove2.me/theorems/950f1e51-8379-598f-af0e-5a25f2609e43
-- title:
--   Mom One: kap Frame
-- statement:
--   The Mom One construction uses the kap Frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/TorsionLiftPairingInOrthogonalFrame.lean#L164-L386
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/TorsionLiftPairingInOrthogonalFrame.lean#L164-L386

import Mathlib
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_22.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ImagQuadraticMaximalOrderArithmeticAtSplitPrime
import Definitions.hex_b7.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsUnitOfLagrangian
import Definitions.hex_2a.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TorsionLiftPairingInOrthogonalFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomOne Formalism.L2.Ker.JMB
open scoped ComplexConjugate BigOperators
open GlobalTheory GlobalTheory.MomOne
open FramePair
open scoped ComplexConjugate BigOperators
open Matrix
open scoped ComplexOrder

theorem GlobalTheory.MomOne.kapFrame : ∀ (q : ℕ) [Fact q.Prime] (lam : _root_.Formalism.L2.Ker.JMB.Qbar →+* ℂ_[q])
    (ι : ℂ ≃+* ℂ_[q]) (g : ℕ) (S : _root_.Formalism.L2.Ker.JMB.Setup g) (x : Fin g → Fin g → ℂ) (a : Fin g → ℕ) (r : ℕ)
    (b : Fin r → Fin g → ℂ) (n m s s₀ : ℕ) (eps : ℂ) (y : Fin r → Fin (q ^ n)),
    (∀ z : _root_.Formalism.L2.Ker.JMB.Qbar, ι (z : ℂ) = lam z) → S.Ok → _root_.GlobalTheory.MomOne.Split S.d q →
    (∀ i, x i ∈ S.La) → (∀ i j, _root_.Formalism.L2.Ker.JMB.beta S.d S.Hm (x i) (x j) = if i = j then (a i : ℂ) else 0) →
    (∀ i, 0 < a i ∧ Nat.Coprime (a i) q) → (∀ i, b i ∈ S.La) → _root_.Formalism.L2.Ker.JMB.IsIdem lam S.d m eps →
    2 * n ≤ m → (s₀ * ∏ i, a i) ∣ s →
    let y' : Fin g → ℂ := fun i => _root_.Formalism.L2.Ker.JMB.beta S.d S.Hm ((s : ℂ) • _root_.Formalism.L2.Ker.JMB.liftY q n eps b y) (x i) / (a i : ℂ);
    (∀ i, _root_.GlobalTheory.MomOne.Good ι S.d n s₀ (y' i)) ∧
      ∀ (A : Fin r → ℤ_[q]) (A' : Fin g → ℤ_[q]),
        (∀ i, _root_.GlobalTheory.MomOne.zc (A' i) =
          ∑ j, _root_.GlobalTheory.MomOne.zc (A j) * ι (_root_.Formalism.L2.Ker.JMB.beta S.d S.Hm (x i) (b j))) →
        _root_.Formalism.L2.Ker.JMB.kap S.Hm (_root_.Formalism.L2.Ker.JMB.vecA n b A) ((s : ℂ) • _root_.Formalism.L2.Ker.JMB.liftY q n eps b y) ∈ _root_.Formalism.L2.Ker.JMB.Qbar ∧
          ι (_root_.Formalism.L2.Ker.JMB.kap S.Hm (_root_.Formalism.L2.Ker.JMB.vecA n b A) ((s : ℂ) • _root_.Formalism.L2.Ker.JMB.liftY q n eps b y)) =
            ∏ i, ι (_root_.GlobalTheory.MomOne.kap1 S.d 1 (y' i)) ^ (PadicInt.toZModPow n (A' i)).val := by sorry
