-- Prove2me | Theorems.hex_4d.hex_d2.Thm_GlobalTheory_T_torsion_lift_pairing_in_orthogonal_frame
-- name    : GlobalTheory.T.torsion_lift_pairing_in_orthogonal_frame
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:40:36.107458+00:00
-- url     : https://prove2.me/theorems/4dd284a1-805c-447e-b058-c5370c265f28
-- title:
--   T: torsion lift pairing in orthogonal frame
-- statement:
--   The T construction uses the torsion lift pairing in orthogonal frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/TorsionLiftPairingInOrthogonalFrameStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/TorsionLiftPairingInOrthogonalFrameStatement.lean#L8-L9

import Mathlib
import Definitions.hex_2a.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TorsionLiftPairingInOrthogonalFrame
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_8a.hex_10.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TorsionLiftPairingInOrthogonalFrameStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.torsion_lift_pairing_in_orthogonal_frame : ∀ (q : ℕ) [Fact q.Prime] (lam : Qbar →+* ℂ_[q]) (ι : ℂ ≃+* ℂ_[q]) (g : ℕ) (S : Setup g) (x : Fin g → Fin g → ℂ) (a : Fin g → ℕ) (r : ℕ) (b : Fin r → Fin g → ℂ) (n m s s₀ : ℕ) (eps : ℂ) (y : Fin r → Fin (q ^ n)), (∀ z : Qbar, ι (z : ℂ) = lam z) → S.Ok → Split S.d q → (∀ i, x i ∈ S.La) → (∀ i j, beta S.d S.Hm (x i) (x j) = if i = j then (a i : ℂ) else 0) → (∀ i, 0 < a i ∧ Nat.Coprime (a i) q) → (∀ i, b i ∈ S.La) → IsIdem lam S.d m eps → 2 * n ≤ m → (s₀ * ∏ i, a i) ∣ s → let y' : Fin g → ℂ := fun i => beta S.d S.Hm ((s : ℂ) • liftY q n eps b y) (x i) / (a i : ℂ); (∀ i, Good ι S.d n s₀ (y' i)) ∧ ∀ (A : Fin r → ℤ_[q]) (A' : Fin g → ℤ_[q]), (∀ i, GlobalTheory.MomOne.zc (A' i) = ∑ j, GlobalTheory.MomOne.zc (A j) * ι (beta S.d S.Hm (x i) (b j))) → kap S.Hm (vecA n b A) ((s : ℂ) • liftY q n eps b y) ∈ Qbar ∧ ι (kap S.Hm (vecA n b A) ((s : ℂ) • liftY q n eps b y)) = ∏ i, ι (kap1 S.d 1 (y' i)) ^ (PadicInt.toZModPow n (A' i)).val := by sorry
