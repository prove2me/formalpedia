-- Prove2me | Theorems.hex_62.hex_5a.Thm_NoisyStorageOT_erasure_delta
-- name    : NoisyStorageOT.erasure_delta
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:53.128648+00:00
-- url     : https://prove2.me/theorems/625a235b-f90a-51ce-b1ac-df03fe4cc351
-- title:
--   Sec. III.B: $\Delta(S_{erase})=1-p_{erase}/2$
-- statement:
--   For every $p\in[0,1]$, the qubit erasure channel $S_p(\rho)=(1-p)\rho\oplus p|e\rangle\langle e|$ satisfies $\Delta(S_p)=1-p/2$.
--
--   Differences from the source:
--   - reading: $\Delta$ is introduced only through the inequality (4) → $\Delta(S)=\sqrt{P_g(X|S(\sigma_+))P_g(X|S(\sigma_\times))}$, the tight value; reason: the paper's maximization of $\Delta$ (Theorem 2), Lemma 3 and the values on pp. 3, 5 and 7 are about the tight value
--   - reading: erasure rate $p_{erase}$ → $p\in[0,1]$; reason: a rate is a probability
-- source:
--   Wehner, Schaffner, Terhal, Cryptography from Noisy Storage, arXiv:0711.2895v3, Sec. III.B, erasure channel ∆(S_erase) (p. 7)

import Mathlib
import Definitions.hex_40.hex_39.Def_NoisyStorageOT_BB84
import Definitions.hex_d4.hex_3e.Def_NoisyStorageOT_Erasure

/-!
# NoisyStorageOT.erasure_delta

Wehner, Schaffner, Terhal, *Cryptography from Noisy Storage*, arXiv:0711.2895v3.

Sec. III.B, `Δ` of the erasure channel (p. 7).

"For an erasure channel with rate `p_erase` it is simple to show that `Δ(S_erase) = 1 − p_erase/2`."
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace NoisyStorageOT

theorem erasure_delta (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    DeltaMap (erasure p) = 1 - p / 2 := by sorry

end NoisyStorageOT
