-- Prove2me | Theorems.hex_a4.hex_6a.Thm_Kyprianou_Ch06_geometricWalkRecordMarginal
-- name    : Kyprianou.Ch06.geometricWalkRecordMarginal
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T12:51:40.647305+00:00
-- url     : https://prove2.me/theorems/a46a4258-e8ee-5368-8e4d-1b11cb853824
-- title:
--   Geometric walk maximum marginal by strict or weak records
-- statement:
--   At an independent geometric epoch the joint time-position maximum law is the geometrically weighted record law multiplied by the probability of a zero maximum index.
-- source:
--   Kyprianou (2006), Exercise 6.9, solution pp. 334–336

import Theorems.hex_1f.hex_69.Thm_Kyprianou_Ch06_weightedConsecutiveIncrementBlocks
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
open MeasureTheory Set Filter Function
open scoped ENNReal BigOperators
set_option autoImplicit false

theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (S : Nat → Omega → Real) (Gamma K : Omega → Nat) (strict : Bool)
    (p : Real) (hp : 0 < p ∧ p < 1)
    (hS : ∀ n, Measurable (S n)) (hGamma : Measurable Gamma)
    (hK : Measurable K) (hKle : ∀ w, K w ≤ Gamma w)
    (hZero : ∀ᵐ w ∂P, S 0 w = 0)
    (hIncrements : ∀ (k : Nat) (A : Fin k → Set Real),
      (∀ i, MeasurableSet (A i)) →
      P {w | ∀ i : Fin k, S (i.val+1) w-S i.val w ∈ A i} =
        ∏ i : Fin k, P {w | S 1 w ∈ A i})
    (hGeo : ∀ n : Nat, P {w | Gamma w = n} = ENNReal.ofReal (p*(1-p)^n))
    (hGeoIndependent : ∀ (n k : Nat) (A : Fin k → Set Real),
      (∀ i, MeasurableSet (A i)) →
      P {w | Gamma w = n ∧ (∀ i : Fin k, S (i.val+1) w-S i.val w ∈ A i)} =
        P {w | Gamma w = n} * P {w | ∀ i : Fin k, S (i.val+1) w-S i.val w ∈ A i})
    (hcriterion : ∀ w k l, Gamma w = k+l → (K w = k ↔
      (∀ j : Nat, j < k → (if strict then S j w < S k w else S j w ≤ S k w)) ∧
      (∀ j : Nat, 0 < j → j ≤ l → (if !strict then S (k+j) w-S k w < 0 else
        S (k+j) w-S k w ≤ 0)))) :
    ∀ (A : Set (Nat × Real)), MeasurableSet A → ∀ k : Nat,
      P {w | K w=k ∧ (K w,S (K w) w) ∈ A} =
        P {w | K w=0} * (ENNReal.ofReal (1-p))^k *
          P {w | (k,S k w) ∈ A ∧ ∀ j : Nat, j<k →
            (if strict then S j w < S k w else S j w ≤ S k w)} := by
  classical
  let R (b : Bool) (x y : Real) : Prop := if b then x < y else x ≤ y
  let I (i : Nat) (w : Omega) := S (i+1) w - S i w
  have hI (i : Nat) : Measurable (I i) := (hS (i+1)).sub (hS i)
  let mu := P.map (S 1)
  let _ : IsProbabilityMeasure mu := Measure.isProbabilityMeasure_map (hS 1).aemeasurable
  let F (n : Nat) (v : Fin n → Real) (j : Nat) : Real :=
    ∑ i ∈ Finset.range j, if h : i < n then v ⟨i,h⟩ else 0
  have hF (n j : Nat) : Measurable (fun v => F n v j) := by
    apply Finset.measurable_sum
    intro i hi
    by_cases h : i < n
    · simpa [h] using (measurable_pi_apply (⟨i,h⟩ : Fin n))
    · simp [h]
  have htel (k n j : Nat) (hj : j ≤ n) (w : Omega) :
      F n (fun i : Fin n => I (k+i.val) w) j = S (k+j) w - S k w := by
    change (∑ i ∈ Finset.range j, if h : i < n then
      S (k+i+1) w-S (k+i) w else 0) = _
    have he : (∑ i ∈ Finset.range j, if h : i < n then
        S (k+i+1) w-S (k+i) w else 0) =
        ∑ i ∈ Finset.range j, (S (k+i+1) w-S (k+i) w) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [dif_pos (lt_of_lt_of_le (Finset.mem_range.mp hi) hj)]
    rw [he]
    exact Finset.sum_range_sub (fun i => S (k+i) w) j
  have hR {T : Type} [MeasurableSpace T] (b : Bool) (f g : T → Real)
      (hf : Measurable f) (hg : Measurable g) :
      MeasurableSet {v | R b (f v) (g v)} := by
    cases b
    · exact measurableSet_le hf hg
    · exact measurableSet_lt hf hg
  let U (A : Set (Nat × Real)) (k : Nat) : Set (Fin k → Real) :=
    {v | (k,F k v k) ∈ A ∧ ∀ j : Nat, j < k → R strict (F k v j) (F k v k)}
  let V (B : Set (Nat × Real)) (l : Nat) : Set (Fin l → Real) :=
    {v | (l,F l v l) ∈ B ∧ ∀ j : Nat, 0 < j → j ≤ l → R (!strict) (F l v j) 0}
  have hU (A : Set (Nat × Real)) (hA : MeasurableSet A) (k : Nat) :
      MeasurableSet (U A k) := by
    change MeasurableSet ({v | (k,F k v k) ∈ A} ∩
      {v | ∀ j : Nat, j < k → R strict (F k v j) (F k v k)})
    apply ((measurable_const.prodMk (hF k k)) hA).inter
    rw [show {v : Fin k → Real | ∀ j : Nat, j < k → R strict (F k v j) (F k v k)} =
      ⋂ j : Nat, {v | j < k → R strict (F k v j) (F k v k)} by ext v; simp]
    apply MeasurableSet.iInter
    intro j
    by_cases hj : j < k
    · simpa only [hj,true_implies] using hR strict _ _ (hF k j) (hF k k)
    · simp [hj]
  have hV (B : Set (Nat × Real)) (hB : MeasurableSet B) (l : Nat) :
      MeasurableSet (V B l) := by
    change MeasurableSet ({v | (l,F l v l) ∈ B} ∩
      {v | ∀ j : Nat, 0 < j → j ≤ l → R (!strict) (F l v j) 0})
    apply ((measurable_const.prodMk (hF l l)) hB).inter
    rw [show {v : Fin l → Real | ∀ j : Nat, 0 < j → j ≤ l → R (!strict) (F l v j) 0} =
      ⋂ j : Nat, {v | 0 < j → j ≤ l → R (!strict) (F l v j) 0} by ext v; simp]
    apply MeasurableSet.iInter
    intro j
    by_cases hj : 0 < j ∧ j ≤ l
    · simpa [hj.1,hj.2] using hR (!strict) _ _ (hF l j) measurable_const
    · rcases not_and_or.mp hj with h | h
      · simp [h]
      · simp [h]
  let L (w : Omega) := Gamma w - K w
  let Y (w : Omega) := (K w,S (K w) w)
  let Z (w : Omega) := (L w,S (Gamma w) w - S (K w) w)
  have hL : Measurable L := hGamma.sub hK
  have hEval (J : Omega → Nat) (hJ : Measurable J) : Measurable (fun w => S (J w) w) :=
    (measurable_from_prod_countable_right (f := fun z : Nat × Omega => S z.1 z.2) hS).comp
      (hJ.prodMk measurable_id)
  have hY : Measurable Y := hK.prodMk (hEval K hK)
  have hZ : Measurable Z := hL.prodMk ((hEval Gamma hGamma).sub (hEval K hK))
  let q := ENNReal.ofReal (1-p)
  let a (A : Set (Nat × Real)) (k : Nat) := q^k * (Measure.pi fun _ : Fin k => mu) (U A k)
  let b (B : Set (Nat × Real)) (l : Nat) := q^l * (Measure.pi fun _ : Fin l => mu) (V B l)
  have hatom (A B : Set (Nat × Real)) (hA : MeasurableSet A)
      (hB : MeasurableSet B) (k l : Nat) :
      P {w | K w = k ∧ L w = l ∧ Y w ∈ A ∧ Z w ∈ B} =
        ENNReal.ofReal p * a A k * b B l := by
    have hq : 0 ≤ 1-p := sub_nonneg.mpr hp.2.le
    have hweight := Kyprianou.Ch06.weightedConsecutiveIncrementBlocks P I hI mu {w | Gamma w = k+l} k l
      (fun C hC => by
        have hh := hGeoIndependent (k+l) (k+l) C hC
        rw [hIncrements (k+l) C hC] at hh
        have hm (i : Fin (k+l)) :
            mu (C i) = P {w | S 1 w ∈ C i} := Measure.map_apply (hS 1) (hC i)
        simp_rw [hm]
        exact hh)
      (U A k) (V B l) (hU A hA k) (hV B hB l)
    let E : Set Omega := {w | K w = k ∧ L w = l ∧ Y w ∈ A ∧ Z w ∈ B}
    let H : Set Omega := {w | Gamma w = k+l} ∩
      {w | (fun i : Fin k => I i.val w) ∈ U A k ∧
        (fun j : Fin l => I (k+j.val) w) ∈ V B l}
    have he : E =ᵐ[P] H := by
      filter_upwards [hZero] with w hw
      apply propext
      change (K w = k ∧ L w = l ∧ Y w ∈ A ∧ Z w ∈ B) ↔ _
      have htel0 (j : Nat) (hj : j ≤ k) :
          F k (fun i : Fin k => I i.val w) j = S j w := by
        simpa [hw] using htel 0 k j hj w
      have htel1 (j : Nat) (hj : j ≤ l) :
          F l (fun i : Fin l => I (k+i.val) w) j = S (k+j) w - S k w :=
        htel k l j hj w
      have hUiff : (fun i : Fin k => I i.val w) ∈ U A k ↔
          (k,S k w) ∈ A ∧ ∀ j : Nat, j < k → R strict (S j w) (S k w) := by
        simp only [U,Set.mem_ofPred_eq]
        rw [htel0 k le_rfl]
        constructor
        · rintro ⟨hA',h⟩
          refine ⟨hA',?_⟩
          intro j hj
          simpa only [htel0 j hj.le] using h j hj
        · rintro ⟨hA',h⟩
          refine ⟨hA',?_⟩
          intro j hj
          rw [htel0 j hj.le]
          exact h j hj
      have hViff : (fun i : Fin l => I (k+i.val) w) ∈ V B l ↔
          (l,S (k+l) w - S k w) ∈ B ∧
            ∀ j : Nat, 0 < j → j ≤ l → R (!strict) (S (k+j) w - S k w) 0 := by
        simp only [V,Set.mem_ofPred_eq]
        rw [htel1 l le_rfl]
        constructor
        · rintro ⟨hB',h⟩
          refine ⟨hB',?_⟩
          intro j hj hjl
          simpa only [htel1 j hjl] using h j hj hjl
        · rintro ⟨hB',h⟩
          refine ⟨hB',?_⟩
          intro j hj hjl
          rw [htel1 j hjl]
          exact h j hj hjl
      change _ ↔ Gamma w = k+l ∧ (fun i : Fin k => I i.val w) ∈ U A k ∧ (fun j : Fin l => I (k+j.val) w) ∈ V B l
      rw [hUiff,hViff]
      constructor
      · rintro ⟨hk,hl,hA',hB'⟩
        have hg : Gamma w = k+l := by have := hKle w; dsimp [L] at hl; omega
        have hc := (hcriterion w k l hg).mp hk
        exact ⟨hg,⟨by simpa [Y,hk] using hA',hc.1⟩,
          ⟨by simpa [Z,L,hk,hg,hl] using hB',hc.2⟩⟩
      · rintro ⟨hg,⟨ha,hbefore⟩,hb,hafter⟩
        have hk := (hcriterion w k l hg).mpr ⟨hbefore,hafter⟩
        have hl : L w = l := by dsimp [L]; omega
        exact ⟨hk,hl,by simpa [Y,hk] using ha,by simpa [Z,L,hk,hg,hl] using hb⟩
    change P E = _
    rw [measure_congr he]
    change P ({w | Gamma w = k+l} ∩ _) = _
    rw [hweight,hGeo (k+l),ENNReal.ofReal_mul hp.1.le,
      ENNReal.ofReal_pow hq,pow_add]
    dsimp [a,b,q]
    ac_rfl

  have hmarg (A : Set (Nat × Real)) (hA : MeasurableSet A) (k : Nat) :
      P {w | K w=k ∧ Y w∈A} =
        ENNReal.ofReal p * a A k * (∑' l, b univ l) := by
    let C (l : Nat) : Set Omega := {w | K w=k ∧ L w=l ∧ Y w∈A ∧ Z w∈univ}
    have hm (l : Nat) : MeasurableSet (C l) :=
      (hK (measurableSet_singleton k)).inter ((hL (measurableSet_singleton l)).inter
        ((hY hA).inter (hZ MeasurableSet.univ)))
    have hd : Pairwise (Disjoint on C) := by
      intro i j hij
      exact Set.disjoint_left.mpr fun w hi hj => hij (hi.2.1.symm.trans hj.2.1)
    have he : {w | K w=k ∧ Y w∈A} = ⋃ l, C l := by
      ext w
      constructor
      · intro hw
        exact mem_iUnion.mpr ⟨L w,hw.1,rfl,hw.2,mem_univ _⟩
      · intro hw
        obtain ⟨l,hl⟩ := mem_iUnion.mp hw
        exact ⟨hl.1,hl.2.2.1⟩
    rw [he,measure_iUnion hd hm]
    simp_rw [C,hatom A univ hA MeasurableSet.univ k]
    rw [ENNReal.tsum_mul_left]
  have hzero : a univ 0 = 1 := by
    have hU0 : U univ 0 = univ := by ext v; simp [U]
    simp [a,hU0]
  have hrho : P {w | K w=0} = ENNReal.ofReal p * (∑' l, b univ l) := by
    simpa only [mem_univ,and_true,hzero,mul_one] using hmarg univ MeasurableSet.univ 0
  intro A hA k
  have hmass : (Measure.pi fun _ : Fin k => mu) (U A k) =
      P {w | (k,S k w) ∈ A ∧ ∀ j : Nat, j<k → R strict (S j w) (S k w)} := by
    have hh := Kyprianou.Ch06.weightedConsecutiveIncrementBlocks P I hI mu univ k 0
      (fun C hC => by
        simp only [univ_inter,measure_univ,one_mul]
        have hm (i : Fin (k+0)) : mu (C i) = P {w | S 1 w ∈ C i} :=
          Measure.map_apply (hS 1) (hC i)
        simp_rw [hm]
        exact hIncrements _ C hC)
      (U A k) univ (hU A hA k) MeasurableSet.univ
    simp only [univ_inter,mem_univ,and_true,measure_univ,one_mul,mul_one] at hh
    rw [← hh]
    apply measure_congr
    filter_upwards [hZero] with w hw
    apply propext
    have htel0 (j : Nat) (hj : j ≤ k) :
        F k (fun i : Fin k => I i.val w) j = S j w := by
      simpa [hw] using htel 0 k j hj w
    change ((k,F k (fun i : Fin k => I i.val w) k) ∈ A ∧
      ∀ j : Nat, j<k → R strict (F k (fun i : Fin k => I i.val w) j)
        (F k (fun i : Fin k => I i.val w) k)) ↔ _
    rw [htel0 k le_rfl]
    constructor
    · rintro ⟨ha,h⟩
      exact ⟨ha,fun j hj => by simpa only [htel0 j hj.le] using h j hj⟩
    · rintro ⟨ha,h⟩
      exact ⟨ha,fun j hj => by simpa only [htel0 j hj.le] using h j hj⟩
  change P {w | K w=k ∧ Y w∈A} = _
  rw [hmarg A hA k,hrho]
  dsimp [a,q]
  rw [hmass]
  ac_rfl

namespace Kyprianou.Ch06
theorem geometricWalkRecordMarginal {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (S : Nat → Omega → Real) (Gamma K : Omega → Nat) (strict : Bool)
    (p : Real) (hp : 0 < p ∧ p < 1)
    (hS : ∀ n, Measurable (S n)) (hGamma : Measurable Gamma)
    (hK : Measurable K) (hKle : ∀ w, K w ≤ Gamma w)
    (hZero : ∀ᵐ w ∂P, S 0 w = 0)
    (hIncrements : ∀ (k : Nat) (A : Fin k → Set Real),
      (∀ i, MeasurableSet (A i)) →
      P {w | ∀ i : Fin k, S (i.val+1) w-S i.val w ∈ A i} =
        ∏ i : Fin k, P {w | S 1 w ∈ A i})
    (hGeo : ∀ n : Nat, P {w | Gamma w = n} = ENNReal.ofReal (p*(1-p)^n))
    (hGeoIndependent : ∀ (n k : Nat) (A : Fin k → Set Real),
      (∀ i, MeasurableSet (A i)) →
      P {w | Gamma w = n ∧ (∀ i : Fin k, S (i.val+1) w-S i.val w ∈ A i)} =
        P {w | Gamma w = n} * P {w | ∀ i : Fin k, S (i.val+1) w-S i.val w ∈ A i})
    (hcriterion : ∀ w k l, Gamma w = k+l → (K w = k ↔
      (∀ j : Nat, j < k → (if strict then S j w < S k w else S j w ≤ S k w)) ∧
      (∀ j : Nat, 0 < j → j ≤ l → (if !strict then S (k+j) w-S k w < 0 else
        S (k+j) w-S k w ≤ 0)))) :
    ∀ (A : Set (Nat × Real)), MeasurableSet A → ∀ k : Nat,
      P {w | K w=k ∧ (K w,S (K w) w) ∈ A} =
        P {w | K w=0} * (ENNReal.ofReal (1-p))^k *
          P {w | (k,S k w) ∈ A ∧ ∀ j : Nat, j<k →
            (if strict then S j w < S k w else S j w ≤ S k w)} := by
  sorry
end Kyprianou.Ch06
