-- Prove2me | Theorems.hex_b9.hex_d7.Thm_ShadowIncapacity_theorem_S24
-- name    : ShadowIncapacity.theorem_S24
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:21:49.41152+00:00
-- url     : https://prove2.me/theorems/b9d7c773-ad33-5ce5-8a13-2083b97766a8
-- title:
--   Theorem S24 — PPT activation: a PPT channel M_H on C⁴ with Q(M_H ⊗ Λ) > 0
-- statement:
--   There exists a channel $M_H:L(\mathbb C^4)\to L(\mathbb C^4)$ whose Choi matrix is PPT and for which $Q(M_H\otimes\Lambda)>0$ (S161).
--
--   Differences from the source:
--   - reading: P, Q the operational unassisted capacities, identified with (S5), (S8) by the quoted coding theorems [29–31] → Pcap, Qcap := sup over n ≥ 1 of P⁽¹⁾(N^{⊗n})/n, Q⁽¹⁾(N^{⊗n})/n (EReal suprema); reason: the paper uses these formulas through quoted coding theorems it does not prove; for P this is the second form of (S8), for Q the limit (S5) equals the supremum by superadditivity
--   - encoding: a channel L(ℂ⁴) → L(ℂ⁴) whose Choi matrix is PPT → M : SOp (Fin 4) (Fin 4) with IsPPTChannel M (channel, Choi matrix with positive partial transpose on the output); reason: Lean convention; same instances
-- source:
--   arXiv:2607.24693v3, Theorem S24, p. S28, PDF 37

import Mathlib
import Definitions.hex_01.hex_53.Def_ShadowIncapacity_Orders
import Definitions.hex_62.hex_72.Def_ShadowIncapacity_Qutrit

namespace ShadowIncapacity

open Matrix
open scoped ComplexOrder Kronecker BigOperators
open BenyOreshkov.AQEC (stinespringMap stinespringComp)

/-- **Theorem S24** (PPT activation of `Λ`; arXiv:2607.24693v3, p. S28). There exists a channel
`M_H : L(C⁴) → L(C⁴)` whose Choi matrix is PPT and for which `Q(M_H ⊗ Λ) > 0` (S161). -/
theorem theorem_S24 :
    ∃ M : SOp (Fin 4) (Fin 4), IsPPTChannel M ∧ 0 < Qcap (tensorMap M Λ) := by sorry

end ShadowIncapacity
