-- Prove2me | Theorems.hex_c1.hex_10.Thm_P06_ProjectiveCoordinateRoot
-- name    : P06_ProjectiveCoordinateRoot
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T07:21:40.270835+00:00
-- url     : https://prove2.me/theorems/c1101392-f454-54c8-82fb-bc36cc5db91f
-- title:
--   A binary slot-linear norm repair from projectively descending disjoint field DAGs
-- statement:
--   Let F₂ ⊆ K ⊆ E be finite fields with explicit binary bases A and B of dimensions r and m. Let b arithmetic DAGs over E compute polynomials pᵢ in n variables, each of degree at most d and supported on a specified variable set, with these sets pairwise disjoint. Write P = Σᵢ pᵢ. Suppose P has no Boolean zero and every coefficient of a⁻¹P belongs to K for a specified nonzero a ∈ E. Put e = [E:K]. Then m = re. From the rescaled, constant-adjusted original DAGs, coordinate compilation constructs the K block polynomials. There exists a K DAG whose binary coordinate compilation computes a slot-linear R of degree at most md with R(x,0)=0 and R(x,x²+x)=1+Norm(P) after coefficient embedding into E, as formal polynomial identities. Here Norm is the product of the m coefficient Frobenius conjugates. The K DAG size is at most H = L+b(20(r+1)²+7)2ʳ+4+10(⌊log₂ e⌋+1), where L charges every expanded local state polynomial q by |supp(q)|(2 deg(q)+4n+4)+1. For G(k,s)=sk+sk(3+6k²), W(t,k,s)=sk(1+2t)+G(k,s), the output size is at most G(r,H), the final conversion work at most W(r,r,H), and the block conversions at most Σᵢ W(m,e,size(pᵢ)+4). The payload inequality charges the scalar, both sets of conversion and multiplication tables, and all original, adjusted, intermediate and final literal words. There is no claimed polynomial-time method for discovering the bases or expanding the local coefficients.
-- source:
--   P06 projective subfield descent for the disjoint norm repair, P06ProjectiveCoordinateRoot.projective_coordinate_root from ProjectiveCoordinateRoot.lean. The result concerns the stated structured input, not arbitrary CNFs.

import Definitions.hex_08.hex_8f.Def_P06ProjectiveCoordinates
open MvPolynomial Module P06TwoTreeCircuit P06SubfieldNorm P06ProjectiveOriginalInput P06ProjectiveCoordinateRoot

theorem P06_ProjectiveCoordinateRoot {K E : Type} [Field K] [CharP K 2] [Field E] [CharP E 2] [Algebra K E]
    {b n r m d : ℕ} [Fintype E] [Fintype K] [Algebra (ZMod 2) K] [Algebra (ZMod 2) E]
    [IsScalarTower (ZMod 2) K E]
    (A : Basis (Fin r) (ZMod 2) K) (B : Basis (Fin m) (ZMod 2) E)
    (a : E) (ha : a ≠ 0) (p : Fin b → FiniteDAG (Fin n) E)
    (vars : Fin b → Finset (Fin n)) (hd : Pairwise (fun i j => Disjoint (vars i) (vars j)))
    (hv : ∀ i z, coeff z (poly (p i)) ≠ 0 → z.support ⊆ vars i)
    (hdeg : ∀ i, (poly (p i)).totalDegree ≤ d)
    (hdesc : ∀ z, ∃ c : K, coeff z (C a⁻¹ * ∑ i, poly (p i)) = algebraMap K E c)
    (hn : ∀ v : Fin n → E, (∀ i, v i = 0 ∨ v i = 1) →
      MvPolynomial.eval v (∑ i, poly (p i)) ≠ 0) :
    let e := finrank K E
    let first := firstOriginalBlock (fun j => poly (p j)) hn
    let src := adjusted a p first
    let blocks := fun i => compiled A B (src i)
    let budget := mergeBudget b r e (localBudget r (fun i => poly (blocks i)))
    m = r * e ∧
    (∑ i, work A B (src i)) ≤ ∑ i, workBudget m e ((p i).size + 4) ∧
    ∃ dag : FiniteDAG (SlotVars n) K,
      let out := compiled bitBasis A dag
      certificate m d (∑ i, poly (p i)) (poly out) ∧
      dag.size ≤ budget ∧ work bitBasis A dag ≤ workBudget r r budget ∧
      out.size ≤ gates r budget ∧
      let tables := tableBits m r e + tableBits r 1 r
      m + tables + (∑ i, (payload m (p i) + payload m (src i) + payload r (blocks i))) +
        payload r dag + payload 1 out ≤
      m + tables + (∑ i, ((p i).size * m + ((p i).size + 4) * m +
        gates e ((p i).size + 4) * r)) + budget * r + gates r budget := by sorry
