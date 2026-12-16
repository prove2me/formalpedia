-- Prove2me | Theorems.hex_c8.hex_6e.Thm_XYSort_RAM_tape_to_solver
-- name    : XYSort.RAM.tape_to_solver
-- status  : Proved
-- author  : @orz
-- created : 2026-12-16T10:00:43.812622+00:00
-- url     : https://prove2.me/theorems/c86e7e52-82a6-5e6b-a127-e2f48f314186
-- title:
--   Decoding finite random words for the sampled-order reduction
-- statement:
--   Fix the arity bound for the real queries. For all sufficiently large $n$, on a program with the prescribed decoding prefix and word factor at least 15, this prefix takes at most $42n^2$ steps. On any fixed input, the probability over sufficiently many independent uniform machine words of failure of the following joint guarantees is at most
--
--   $$
--   3n^{-9}+n^{-10}+2n^{-6}.
--   $$
--
--   The keys are distinct, their initial segment selects a good sample, the destination array records the decoded queries, and those queries determine a family of matchings with the subsequent reduction and search guarantees. This supplies the finite-word counterpart of the ideal sampling argument.
-- source:
--   Or Zamir, Sorting X + Y in O(n² log log n) Time, https://zamir.prof/pub/xysort.pdf, pp. 4–6 and 14–18, Sections 3 and 6. The statement records an intermediate step of the formal proof.

import Definitions.hex_5f.hex_c9.Def_XYSortInterfaces

namespace XYSort.RAM
open Finset Filter Signed Cross
/-- The random tape now supplies the actual three arrays. For the later
samples we retain separate finite probability bounds. The block solver is
the recursive dyadic algorithm. Reconstruction uses one pivot determinant.
There is no assertion here about the time of executing the middle stages. -/
theorem tape_to_solver (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ inst : NeZero (sampleDenom n),
    let Ω := @samples n (sampleDenom n) inst
    let s := sampleLength n
    let b := scales n
    decodedTime n ≤ 42*n^2 ∧
    ∀ (P : Program) (t : ℕ), 15 ≤ P.factor → decodedTime n ≤ t →
    Segment P 0 (decodedArrays.code 0) → ∀ X Y : Fin n → ℝ,
      ∃ ε, Perturbation X Y C ε ∧
      ∃ E : (Cell n → Fin (sampleDenom n)) → Fin s → Cell n,
      (∀ x ∈ Ω, StrictMono (trueRank X Y ∘ E x) ∧ ∀ v, x v = 0 ↔ ∃ i, E x i = v) ∧
      ∃ bad : Finset (Words P n t),
      (bad.card:ℝ) / Fintype.card (Words P n t) ≤
        3/(n:ℝ)^9 + 1/(n:ℝ)^10 + 2/(n:ℝ)^6 ∧
      ∀ w ∉ bad,
        let y := decodeQueries b (queryWords P X Y w)
        let z := run P X Y (padWords P w) (decodedTime n)
        z.pc = decodedArrays.size ∧ z.reg 0 = n ∧ z.reg 4 = s ∧ z.reg 5 = b ∧
        (∀ i : Fin s, z.mem (1+2*n^2+i.val) = destination i (y i)) ∧
        (∀ p : Cell n, z.mem (1+(indexCell n p).val) = (selectionKeys P X Y w p).val) ∧
        Function.Injective (selectionKeys P X Y w) ∧
        ∃ x ∈ Ω, chosenCells x = firstWords s (selectionKeys P X Y w) ∧
        (∀ k, (bucket x (trueRank X Y) k).card ≤ (Lpar n)^5) ∧
        GoodSample x (trueRank X Y) (Lpar n) ∧
        ∃ R : Fin (matchingCount n) → Finset (Cell n × Cell n),
          QueryPartition (trueRank X Y) (E x) y R ∧ AcceptsModel X Y R ∧
          let M := ∑ j, (R j).card
          let a := fun p : Input n => if p.1 then perturbY Y ε p.2 else perturbX X ε p.2
          ∃ (tag : Fin M → Fin (matchingCount n)) (P Q : Fin M → IndexPair n),
            (∀ i, 0 < gap P Q a i) ∧ Monotone (gap P Q a) ∧
            (∀ r : Cell n → ℕ, (∑ j, ((R j).filter fun e => r e.2 < r e.1).card) =
              (univ.filter fun i => r (P i) < r (Q i)).card) ∧
            ∃ (K : ℕ) (D : HeavyData n M K), HeavyOK tag P Q (lightR n) D ∧
            ∃ B : Finset (RoundTape n),
              (B.card : ℝ) / Fintype.card (RoundTape n) ≤ 3/(n:ℝ)^9 ∧
              ∀ T ∉ B, ∃ F : Family M, Encoded P Q T D F ∧ PivotRecovery P Q T D F ∧
                (∀ y : F.Tape n, (∑ i, F.solverBits y i) ≤ 5000000*n*ell n) ∧
                SolvedBlocks X Y x P Q F := by sorry
end XYSort.RAM
