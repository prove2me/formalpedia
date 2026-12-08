-- Prove2me | Theorems.hex_d6.hex_e2.Thm_ShadowIncapacity_theorem_S17
-- name    : ShadowIncapacity.theorem_S17
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:21:29.251861+00:00
-- url     : https://prove2.me/theorems/d6e2c184-dce0-504f-8537-d2bfbe5d29bc
-- title:
--   Theorem S17 — universal activation: P(M) > 0 ⟹ Q(M ⊗ Λ) > 0
-- statement:
--   For every finite-dimensional quantum channel $M:A\to B$, $P(M)>0\implies Q(M\otimes\Lambda)>0$ (S104), where $M\otimes\Lambda:L(H_A\otimes\mathbb C^3)\to L(H_B\otimes\mathbb C^3)$ and one use of $M\otimes\Lambda$ is one use of each factor.
--
--   Differences from the source:
--   - reading: P, Q the operational unassisted capacities, identified with (S5), (S8) by the quoted coding theorems [29–31] → Pcap, Qcap := sup over n ≥ 1 of P⁽¹⁾(N^{⊗n})/n, Q⁽¹⁾(N^{⊗n})/n (EReal suprema); reason: the paper uses these formulas through quoted coding theorems it does not prove; for P this is the second form of (S8), for Q the limit (S5) equals the supremum by superadditivity
--   - encoding: S(E)_ω, I(U;E)_ω computed with the isometric extension V → S(E) computed as S(RB) of (id_R ⊗ N)(ψ_RA) for the canonical purification ψ_RA; reason: ω_RBE is pure, so S(E) = S(RB) for every V; same values
--   - encoding: quantum channels (CPTP maps) → functions on matrices satisfying IsChannel (complex-linear, CP for every reference Fin r, TP); reason: Lean convention; same instances
--   - encoding: finite-dimensional input and output spaces of M → arbitrary finite types A, B; reason: every finite-dimensional Hilbert space has a finite orthonormal basis; same instances
-- source:
--   arXiv:2607.24693v3, Theorem S17, p. S21, PDF 30

import Mathlib
import Definitions.hex_01.hex_53.Def_ShadowIncapacity_Orders
import Definitions.hex_62.hex_72.Def_ShadowIncapacity_Qutrit

namespace ShadowIncapacity

open Matrix
open scoped ComplexOrder Kronecker BigOperators
open BenyOreshkov.AQEC (stinespringMap stinespringComp)

/-- **Theorem S17** (Universal activation by `Λ`; arXiv:2607.24693v3, p. S21). For every
finite-dimensional quantum channel `M : A → B`, `P(M) > 0 ⟹ Q(M ⊗ Λ) > 0` (S104). -/
theorem theorem_S17 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (M : SOp A B) (hM : IsChannel M) (hP : 0 < Pcap M) :
    0 < Qcap (tensorMap M Λ) := by sorry

end ShadowIncapacity
