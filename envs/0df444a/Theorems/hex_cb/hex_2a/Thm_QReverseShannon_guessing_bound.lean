-- Prove2me | Theorems.hex_cb.hex_2a.Thm_QReverseShannon_guessing_bound
-- name    : QReverseShannon.guessing_bound
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:46:29.234792+00:00
-- url     : https://prove2.me/theorems/cb2a2ac6-5ce0-539d-a96d-dd49f6210f01
-- title:
--   Guessing bound — $m$ forward cbits transmit $m+k$ bits with success probability $\le2^{-k}$
-- statement:
--   Let $m,k\in\mathbb N$. Consider any protocol in which Alice sends $m$ one-bit classical messages to Bob, interleaved with arbitrary quantum messages from Bob to Alice, starting from an arbitrary shared pure state. Then a uniformly random $(m+k)$-bit string is transmitted with average success probability at most $2^{-k}$.
--
--   Differences from the source:
--   - reading: m + k bits 'only with success probability ≤ 2^{−k}' → average success probability over a uniformly random (m+k)-bit message; reason: footnote 12: 'success probability q on a randomly chosen m + k-bit input'
--   - encoding: m forward cbits assisted by arbitrary back communication and entanglement → m rounds, each with one dephased forward bit, followed by an arbitrary quantum message from Bob, from an arbitrary shared pure state; isometric local operations; Bob's output measured in the computational basis; reason: back messages before the first bit are part of the shared state; mixed shared states and POVMs are purified/dilated into these
-- source:
--   Bennett, Devetak, Harrow, Shor, Winter, The quantum reverse Shannon theorem and resource tradeoffs for simulating quantum channels, arXiv:0912.5537v5, Sec. IV-E1 and footnote 12, pp. 27-28

import Definitions.hex_a6.hex_59.Def_QReverseShannon_Assisted

/-!
Bennett, Devetak, Harrow, Shor, Winter, arXiv:0912.5537v5, Sec. IV-E1 and footnote 12, pp. 27-28:
"m forward cbits, assisted by arbitrary back communication and entanglement, can transmit m + k
bits only with success probability `≤ 2^{−k}`. The proof is folklore. We call this principle the
guessing bound". Footnote 12: "Suppose a protocol exists that achieves success probability q on a
randomly chosen m + k-bit input. … Thus we obtain `q ≤ 2^{−k}`."
-/

namespace QReverseShannon

/-- **The guessing bound.** A protocol in which Alice sends `m` one-bit classical messages to Bob,
interleaved with arbitrary quantum messages from Bob to Alice and assisted by an arbitrary shared
pure state, transmits a uniformly random `(m + k)`-bit string with average success probability at
most `2^{−k}`. -/
theorem guessing_bound (m k : ℕ) (SA SB : Type) [Fintype SA] [DecidableEq SA] [Fintype SB]
    [DecidableEq SB] (ω : SA × SB → ℂ) (hω : IsUnitVec ω) (GB : ℕ → Type) [∀ t, Fintype (GB t)]
    [∀ t, DecidableEq (GB t)]
    (P : Proto (Fin (m + k) → Fin 2) Unit Unit (Fin (m + k) → Fin 2) SA SB (fun _ => Fin 2)
      (fun _ => Fin 2) GB)
    (hr : P.r = m) (hP : P.IsIsometric) :
    successProb P (fun _ => dephaseBit) (fun _ => id) (ketbra ω) ≤ (1 / 2 : ℝ) ^ k := by sorry

end QReverseShannon
