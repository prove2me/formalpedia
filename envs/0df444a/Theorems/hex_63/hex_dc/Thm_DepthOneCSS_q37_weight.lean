-- Prove2me | Theorems.hex_63.hex_dc.Thm_DepthOneCSS_q37_weight
-- name    : DepthOneCSS.q37_weight
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:17:02.600487+00:00
-- url     : https://prove2.me/theorems/63dc1e76-fe1b-5530-b10e-41bcc86bacef
-- title:
--   Optimal check weight — every generating set of lift:ghz37 or $Q_{37}$ needs weight 8, of the all-plus code weight 10
-- statement:
--   Every finite generating set of the stabilizer group of lift:ghz37, and of $Q_{37}$, mixed X/Z generators allowed, contains a generator of weight at least 8; the checks of Table IV have weight at most 8 (some exactly 8), so $Wt=8$ is optimal. For the all-plus kernel on the same sets (uqlc:Fano37), every generating set contains a generator of weight at least 10 and a generating set of weight at most 10 exists; this code is valid with $k=1$, $d=7$ and sets $F_i$ of at most three qubits: $[[37,1,7,10,3]]$.
--
--   Differences from the source:
--   - encoding: qubits labelled 1, …, n → index i : Fin n is qubit i + 1 (lab, labSet, qb); reason: Lean convention, no instance changes
--   - encoding: distances d_X, d_Z, d, d_part are minima, ∞ for a code without logical operators (Appendix A 4) → ℕ∞-valued infima, ⊤ for an empty set; reason: Lean convention; the paper's ∞, same values on every instance
--   - encoding: Q37, the code obtained from lift:ghz37 by the 304-CNOT final circuit (not listed) → q37: the positive CSS code whose stabilizer spaces are spanned by the 18 + 18 checks of Table IV, transcribed from the page image (p. 22); reason: the paper states that the final circuit reproduces exactly the stabilizer spaces of Table IV; the circuit itself is not printed
--   - reading: 'any full stabilizer generating set, mixed X/Z generators allowed' → any finite set of pairs (a, b) (the Pauli X(a)Z(b) up to phase) spanning S_X × S_Z; weight |supp a ∪ supp b|; reason: the stabilizer group modulo phases of a positive CSS code is S_X × S_Z
-- source:
--   arXiv:2610.06730v1, Optimal check weight (Appendix B 2, PDF 20), p. 20

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_bf.hex_64.Def_DepthOneCSS_Coupling
import Definitions.hex_5a.hex_79.Def_DepthOneCSS_Clifford
import Definitions.hex_61.hex_1a.Def_DepthOneCSS_Q37

set_option autoImplicit false

open Finset Matrix Complex

namespace DepthOneCSS

/-- Optimal check weight (Appendix B 2, p. 20). Every full stabilizer generating set of
lift:ghz37 or of `Q37`, mixed X/Z generators allowed, has a generator of weight at least eight;
the checks of Table IV have weight at most eight (some exactly eight), so `Wt = 8` is optimal.
For the all-plus kernel on the same sets, every generating set needs weight at least ten and a
generating set of weight at most ten exists: uqlc:Fano37 is a `[[37,1,7,10,3]]` code (sets `F_i`
of at most three qubits). -/
theorem q37_weight :
    (∀ G : Finset (BVec (Fin 37) × BVec (Fin 37)),
      Submodule.span (ZMod 2) (G : Set (BVec (Fin 37) × BVec (Fin 37))) = ghz37.stabPairs →
        ∃ g ∈ G, 8 ≤ CSSCode.pairWt g) ∧
    (∀ G : Finset (BVec (Fin 37) × BVec (Fin 37)),
      Submodule.span (ZMod 2) (G : Set (BVec (Fin 37) × BVec (Fin 37))) = q37.stabPairs →
        ∃ g ∈ G, 8 ≤ CSSCode.pairWt g) ∧
    (∀ c ∈ q37XChecks ++ q37ZChecks, wt (lab c : BVec (Fin 37)) ≤ 8) ∧
    (∃ c ∈ q37XChecks ++ q37ZChecks, wt (lab c : BVec (Fin 37)) = 8) ∧
    (∀ G : Finset (BVec (Fin 37) × BVec (Fin 37)),
      Submodule.span (ZMod 2) (G : Set (BVec (Fin 37) × BVec (Fin 37))) = fano37.stabPairs →
        ∃ g ∈ G, 10 ≤ CSSCode.pairWt g) ∧
    (∃ G : Finset (BVec (Fin 37) × BVec (Fin 37)),
      Submodule.span (ZMod 2) (G : Set (BVec (Fin 37) × BVec (Fin 37))) = fano37.stabPairs ∧
        ∀ g ∈ G, CSSCode.pairWt g ≤ 10) ∧
    fano37.IsValid ∧ fano37.numLogical = 1 ∧ fano37.dist = 7 ∧
    ∀ i, (setF ghzM i).card ≤ 3 := by sorry

end DepthOneCSS
