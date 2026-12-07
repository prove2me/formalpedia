-- Prove2me | Theorems.hex_7a.hex_b1.Thm_IntrinsicCutCost_proposition_4_1
-- name    : IntrinsicCutCost.proposition_4_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:18:22.0287+00:00
-- url     : https://prove2.me/theorems/7ab1de67-d246-50ed-b0c8-aa19d901240a
-- title:
--   Proposition 4.1: sixty Bell pairs for the gross-code half-torus
-- statement:
--   For the gross code $[[144,12,12]]$ and the half-torus cut $U$ (both species in the columns $0\le i<6$):
--
--   1. in each half, the 36 original checks supported there form a basis of the full supported stabilizer space;
--   2. every original check has weight six, and some set of original checks, 72 local and 60 crossing, is a basis of the full stabilizer space, with data-qubit incidence at most six;
--   3. $\chi_U(S)=132-36-36=60$;
--   4. with arbitrary local processing, sufficient local storage and free classical communication, 60 shared Bell pairs implement the exact syndrome instrument of all 144 original checks, with the data output at its original sites;
--   5. no protocol supplied only with Bell pairs and product local work registers uses fewer than 60 pairs across this cut.
--
--   The optimum is reached with the original sparse checks, by deleting dependent crossing checks.
--
--   **Formalization Note** "The exact syndrome instrument including all 144 original outcome bits" is exactness for the redundant 144-check list: the projector of a 144-bit string is the product of the 144 check projectors, which vanishes on strings inconsistent with the group relations.
--
--   Differences from the source:
--   - reading: χ_U = 60 (eq. (4.1), stated before the proposition) → included as a clause; reason: the proposition's optimality depends on it
--   - encoding: original outcome bits as rows 6i + j with column offsets 0 and 72 → checks and data indexed by (type or species, i, j); reason: a relabeling of rows and columns
--   - encoding: product local work registers → every ancilla that does not hold a Bell-pair half starts in |0⟩; reason: preparing any product state from |0⟩ is a free local instrument and uses no Bell pair
-- source:
--   Chia-Tung Chu, The Intrinsic Cost of Quantum Syndrome Extraction, arXiv:2609.39705v2, Proposition 4.1 and eq. (4.1), p. 20; Appendix B.5, eqs. (B.5)-(B.7), pp. 44-45

import Mathlib
import Definitions.hex_22.hex_3f.Def_IntrinsicCutCost_Quantum
import Definitions.hex_8b.hex_e0.Def_IntrinsicCutCost_Stabilizer
import Definitions.hex_60.hex_71.Def_IntrinsicCutCost_Circuit
import Definitions.hex_cf.hex_ce.Def_IntrinsicCutCost_Network
import Definitions.hex_fd.hex_cf.Def_IntrinsicCutCost_GrossCode

namespace IntrinsicCutCost

open Matrix

/-- Proposition 4.1 (arXiv:2609.39705v2, p. 20, eq. (4.1); Appendix B.5): for the gross code and
the half-torus cut `U` (both species with `i < 6`):
1. in each half, the 36 original checks supported there form a basis of the supported
   stabilizer space;
2. some set of original checks, 72 local and 60 crossing, is a basis of `S` (all original checks
   have weight six; the basis has data-qubit incidence at most six);
3. `χ_U = 60`;
4. with free local processing, sufficient local storage and free classical communication,
   60 shared Bell pairs implement the exact syndrome instrument of all 144 original checks, with
   the data output at its original sites;
5. no protocol supplied only with Bell pairs and product local registers uses fewer pairs. -/
theorem proposition_4_1 :
    (∀ H ∈ ({grossHalf, grossHalfᶜ} : Finset (Finset GrossQ)),
      (Finset.univ.filter fun c : GrossChk => grossSupp c ⊆ H).card = 36 ∧
      LinearIndependent (ZMod 2)
        (fun c : ↥(Finset.univ.filter fun c : GrossChk => grossSupp c ⊆ H) => grossBin c.1) ∧
      Submodule.span (ZMod 2)
          (grossBin '' ↑(Finset.univ.filter fun c : GrossChk => grossSupp c ⊆ H)) =
        supportedIn grossList.space (H : Set GrossQ)) ∧
    (∀ c : GrossChk, (bsupp (grossBin c)).card = 6) ∧
    (∃ T : Finset GrossChk,
      LinearIndependent (ZMod 2) (fun c : ↥T => grossBin c.1) ∧
      Submodule.span (ZMod 2) (grossBin '' ↑T) = grossList.space ∧
      (T.filter fun c => grossSupp c ⊆ grossHalf ∨ grossSupp c ⊆ grossHalfᶜ).card = 72 ∧
      (T.filter fun c => ¬ (grossSupp c ⊆ grossHalf ∨ grossSupp c ⊆ grossHalfᶜ)).card = 60 ∧
      ∀ q : GrossQ, (T.filter fun c => q ∈ bsupp (grossBin c)).card ≤ 6) ∧
    chi grossList.space (grossHalf : Set GrossQ) = 60 ∧
    (∃ π : NetProtocol (bipOwn grossHalf) (some ∅) (Fin grossList.r → ZMod 2),
      π.nBell = 60 ∧ π.IsExact grossList) ∧
    ∀ π : NetProtocol (bipOwn grossHalf) (some ∅) (Fin grossList.r → ZMod 2),
      π.IsExact grossList → 60 ≤ π.nBell := by sorry

end IntrinsicCutCost
