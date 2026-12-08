-- Prove2me | Theorems.hex_9f.hex_8b.Thm_ShadowIncapacity_corollary_S26
-- name    : ShadowIncapacity.corollary_S26
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:21:42.353156+00:00
-- url     : https://prove2.me/theorems/9f8beabc-cbb7-5c90-a8b6-03abc3498021
-- title:
--   Corollary S26 — two zero-private-capacity factors A₀ = N₀, B₀ = E_{2,1/2} ⊗ Λ with Q(A₀ ⊗ B₀) > 0
-- statement:
--   Let $N_0:L(\mathbb C^4)\to L(\mathbb C^4)$ be a channel with $P(N_0)=0$ and $P(N_0\otimes E_{2,1/2})>0$ (S163), and put $A_0:=N_0$, $B_0:=E_{2,1/2}\otimes\Lambda$ (S165). Then $P(A_0)=P(B_0)=0$ and $Q(A_0\otimes B_0)>0$ (S166). The input–output dimensions of $A_0$ and $B_0$ are $4\to4$ and $6\to9$.
--
--   Differences from the source:
--   - generalization: N₀ the specific channel of Ref. [26], Eq. (2.2) (not defined in this paper), for which Ref. [26], Theorem 1 gives (S163) → every channel N₀ : L(ℂ⁴) → L(ℂ⁴) satisfying (S163): P(N₀) = 0 and P(N₀ ⊗ E_{2,1/2}) > 0; reason: the paper's proof uses only (S163); by Ref. [26], Theorem 1 the paper's N₀ satisfies it, so the statement specializes to the source
--   - reading: P, Q the operational unassisted capacities, identified with (S5), (S8) by the quoted coding theorems [29–31] → Pcap, Qcap := sup over n ≥ 1 of P⁽¹⁾(N^{⊗n})/n, Q⁽¹⁾(N^{⊗n})/n (EReal suprema); reason: the paper uses these formulas through quoted coding theorems it does not prove; for P this is the second form of (S8), for Q the limit (S5) equals the supremum by superadditivity
--   - encoding: E_{2,1/2} : L(ℂ²) → L(ℂ² ⊕ ℂ|e⟩) → output index type Option (Fin 2), none the flag; dimensions 6 → 9 as card (Fin 2 × Fin 3) = 6 and card (Option (Fin 2) × Fin 3) = 9; reason: Lean convention; same instances
-- source:
--   arXiv:2607.24693v3, Corollary S26, p. S29, PDF 38

import Mathlib
import Definitions.hex_01.hex_53.Def_ShadowIncapacity_Orders
import Definitions.hex_62.hex_72.Def_ShadowIncapacity_Qutrit
import Definitions.hex_1b.hex_bf.Def_ShadowIncapacity_Activation

namespace ShadowIncapacity

open Matrix
open scoped ComplexOrder Kronecker BigOperators
open BenyOreshkov.AQEC (stinespringMap stinespringComp)

/-- **Corollary S26** (Quantum activation of two nonprivate factors; arXiv:2607.24693v3, p. S29),
stated for every channel `N₀ : L(C⁴) → L(C⁴)` with the property (S163) that Ref. [26], Theorem 1
proves for its channel: `P(N₀) = 0` and `P(N₀ ⊗ E_{2,1/2}) > 0`. With `A₀ := N₀` and
`B₀ := E_{2,1/2} ⊗ Λ` (S165): `P(A₀) = P(B₀) = 0` and `Q(A₀ ⊗ B₀) > 0` (S166); the input–output
dimensions of `A₀` and `B₀` are `4 → 4` and `6 → 9`. -/
theorem corollary_S26 (N₀ : SOp (Fin 4) (Fin 4)) (hN₀ : IsChannel N₀) (hP₀ : Pcap N₀ = 0)
    (hact : 0 < Pcap (tensorMap N₀ erasureHalf)) :
    Pcap N₀ = 0 ∧ Pcap (tensorMap erasureHalf Λ) = 0 ∧
    0 < Qcap (tensorMap N₀ (tensorMap erasureHalf Λ)) ∧
    Fintype.card (Fin 4) = 4 ∧ Fintype.card (Fin 2 × Fin 3) = 6 ∧
    Fintype.card (Option (Fin 2) × Fin 3) = 9 := by sorry

end ShadowIncapacity
