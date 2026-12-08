-- Prove2me | Theorems.hex_6d.hex_fb.Thm_QReverseShannon_theorem_15
-- name    : QReverseShannon.theorem_15
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:44:22.146686+00:00
-- url     : https://prove2.me/theorems/6dfbd0ec-28a3-54ac-aa17-cf5b8435c2b8
-- title:
--   Theorem 15 — clueless Eve channel lower bound (corrected: coefficient $\tfrac18$)
-- statement:
--   Let $d\ge1$ and $n,k\in\mathbb N$. Let $P$ be a protocol from Alice's input $A^n$ to Bob's output $B^n$, with $A=B=\mathbb C^{d+1}$, that starts from $k$ ebits and sends $q$ qubits in total, in either direction. If $\|P-\mathcal N_d^{\otimes n}\|_\diamond\le\varepsilon$, then $q\ge\tfrac18n\log_2d-1-8\sqrt\varepsilon\,n\log_2d$.
--
--   Differences from the source:
--   - correction: q ≥ (1/4) n log d − 1 − 8√ε n log d → q ≥ (1/8) n log d − 1 − 8√ε n log d; reason: the proof's final chain (p. 31) ends with 2q ≥ (1 + ½ n log d) − 2q − δ, δ = 32√ε n log d + 5, i.e. q ≥ (1/8) n log d − 1 − 8√ε n log d; the −1 and −8√ε n log d of the statement are this chain divided by 4, so the 1/4 is an arithmetic slip; the printed constant is not refuted
--   - encoding: a protocol using q qubits of communication (total, in either direction) and k ebits → rounds with q_f(t) forward and q_b(t) backward qubits, q = Σ_t (q_f(t) + q_b(t)), k ebits as static state, isometric local operations, everything but Bob's B^n discarded at the end; reason: the paper purifies the protocol in this canonical way (p. 30)
--   - encoding: ‖·‖_⋄ (Sec. I-B) → bound on ‖(id ⊗ (P − N_d^{⊗n}))(Φ_ρ)‖₁ for every input ρ, no factor 1/2; reason: the paper's convention
--   - encoding: N_d defined for 'd' → 1 ≤ d; n ∈ ℕ (n = 0 trivial); reason: N_d is undefined at d = 0
-- source:
--   Bennett, Devetak, Harrow, Shor, Winter, The quantum reverse Shannon theorem and resource tradeoffs for simulating quantum channels, arXiv:0912.5537v5, Theorem 15, p. 30

import Definitions.hex_c0.hex_ec.Def_QReverseShannon_Resources
import Definitions.hex_7c.hex_f4.Def_QReverseShannon_Examples

/-!
Bennett, Devetak, Harrow, Shor, Winter, arXiv:0912.5537v5, Theorem 15, p. 30: "Let P be a protocol
using q qubits of communication (total, in either direction) and k ebits. If
`‖P − N_d^{⊗n}‖_⋄ ≤ ε` then `q ≥ (1/4) n log d − 1 − 8√ε n log d`." (Corrected coefficient `1/8`:
the proof's final chain on p. 31 gives `2q ≥ 1 + (1/2) n log d − 2q − δ` with
`δ = 32√ε n log d + 5`.)
-/

open Matrix

namespace QReverseShannon

/-- **Theorem 15 (clueless Eve channel; corrected coefficient).** Let `P` be a protocol from Alice's
input `A^n` (`A = ℂ^{d+1}`) to Bob's output `B^n` (`B = ℂ^{d+1}`) that starts from `k` ebits and
sends `q = ∑_t (q_f(t) + q_b(t))` qubits in total, in either direction (isometric local operations,
everything else discarded at the end). If the channel it implements is within `ε` of `N_d^{⊗n}` in
diamond norm, then `q ≥ (1/8) n log₂ d − 1 − 8√ε n log₂ d`. -/
theorem theorem_15 (d : ℕ) (hd : 1 ≤ d) (n k : ℕ) (ε : ℝ) (qf qb : ℕ → ℕ)
    (P : Proto (Fin n → Fin (d + 1)) Unit Unit (Fin n → Fin (d + 1)) (StdShare k 1) (StdShare k 1)
      (fun t => QMsg (qf t) 0) (fun t => QMsg (qf t) 0) (fun t => QMsg (qb t) 0))
    (hP : P.IsIsometric)
    (hsim : DiamondLE
      (fun X : Matrix (Fin n → Fin (d + 1)) (Fin n → Fin (d + 1)) ℂ =>
        Matrix.of fun b b' : Fin n → Fin (d + 1) =>
          discardJ (P.map (fun _ => msgLink) (fun _ => msgLink) (ketbra (stdShareVec k 1))
            (Matrix.of fun x x' : (Fin n → Fin (d + 1)) × Unit => X x.1 x'.1)) ((), b) ((), b'))
      (chanOf (isoPow (isoNd d) n)) ε) :
    (1 / 8 : ℝ) * n * Real.logb 2 d - 1 - 8 * Real.sqrt ε * n * Real.logb 2 d ≤
      ((∑ t ∈ Finset.range P.r, (qf t + qb t) : ℕ) : ℝ) := by sorry

end QReverseShannon
