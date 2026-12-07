-- Prove2me | Theorems.hex_93.hex_b1.Thm_Kyprianou_Ch10_Draft_exercise_10_3_repaired
-- name    : Kyprianou.Ch10.Draft.exercise_10_3_repaired
-- status  : Open
-- author  : @pageman
-- created : 2026-12-07T10:33:09.647743+00:00
-- url     : https://prove2.me/theorems/93b1b5c1-2339-5d19-b83e-47265bdbfc9e
-- title:
--   Exercise 10.3 REPAIRED parent twin: part i + part ii + repaired iii + part iv
-- statement:
--   Repaired twin of Exercise 10.3 (Kyprianou 2006, Ch.10). Identical hypotheses to the published parent exercise_10_3; the conclusion is the conjunction of the four parts with part (iii) replaced by its repaired twin: part i (Proved), part ii (Open, blocked on the tilted supermartingale lemma M3), the repaired part iii (Proved, clause (A) gated on FiniteXLogX), and part iv (Proved). The published iii and the published parent are untouched; this is a preparatory, ruling-preserving twin for the v4 root (Option A). Glue proof is NOT filed: it waits on part ii.
-- source:
--   Kyprianou (2006), Chapter 10, Exercise 10.3; repaired parent twin prepared 2026-12-07 (closers leaf 4, per V4_DELTA.md Option A step A1). Original PDF SHA-256 3696f4b3373cabcd968e300994fdd70a04df97b57a16837ad672bac5a1c269bf.

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Draft.exercise_10_3_repaired :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (rho : ℝ),
  HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
  ConservativePopulation Y → HasIdentifiedMechanism Y T →
  HasRightSlope (Mechanism.psi T) (rho : EReal) →
  0 ≤ rho → T.killing = 0 →
  Tendsto
    (fun θ : Time =>
      deriv (fun r : ℝ => Mechanism.psi T (Real.toNNReal r)) (θ : ℝ))
    atTop atTop →
  (∃ a : Time, 0 < a ∧
    (∫⁻ s in Set.Ici (a : ℝ),
      (if 0 < Mechanism.psi T (Real.toNNReal s) then
        ENNReal.ofReal (1 / Mechanism.psi T (Real.toNNReal s))
       else (⊤ : Mass)) ∂ (volume : Measure ℝ)) < ⊤) →
    (Kyprianou.Ch10.StageDExercises.exercise10_3_part_i Y T rho ∧
     Kyprianou.Ch10.StageDExercises.exercise10_3_part_ii Y T rho ∧
     (0 < rho →
    ((Kyprianou.Ch10.StageDExercises.FiniteXLogX T → ∀ θ : Time, 0 < θ →
       let I : ℝ :=
         ∫ s in Set.Ioc (0 : ℝ) (θ : ℝ),
           (Mechanism.psi T (Real.toNNReal s) - rho * s) / (s ^ 2) ∂
             (volume : Measure ℝ)
       0 ≤ I ∧
       I = (T.gaussianVariance : ℝ) * (θ : ℝ) / 2 +
         ∫ z : Time, (z : ℝ) *
           (∫ lambda in Set.Ioc (0 : ℝ) ((θ : ℝ) * (z : ℝ)),
             (Real.exp (-lambda) - 1 + lambda) / (lambda ^ 2) ∂
               (volume : Measure ℝ)) ∂ T.jumps) ∧
     (Kyprianou.Ch10.StageDExercises.FiniteXLogX T ↔
       ∃ epsilon : Time, 0 < epsilon ∧
         (∫⁻ s in Set.Ioc (0 : ℝ) (epsilon : ℝ),
           ENNReal.ofReal
             (1 / (rho * s) -
               1 / Mechanism.psi T (Real.toNNReal s)) ∂
                 (volume : Measure ℝ)) < ⊤))) ∧
     Kyprianou.Ch10.StageDExercises.exercise10_3_part_iv Y T rho) := by
  sorry
