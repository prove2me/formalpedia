-- Prove2me | Theorems.hex_7b.hex_30.Thm_CityOT_egl_correct
-- name    : CityOT.egl_correct
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T22:25:04.929347+00:00
-- url     : https://prove2.me/theorems/7b30f27e-f58c-53e2-9207-72d7179c3479
-- title:
--   EGL oblivious transfer is correct
-- statement:
--   Let $P$ be a trapdoor permutation family on a finite set $X$ whose inverse is correct: $f^{-1}_{t}(f_k(x))=x$ for every key pair $(k,t)$ produced by key generation. In the Even–Goldreich–Lempel protocol the sender with bits $(b_0,b_1)$ sends a public key $k$; the receiver with choice $\sigma$ sends $(y_0,y_1)$ with $y_\sigma=f_k(x)$ and $y_{1-\sigma}=y'$; the sender replies $c_i=b_i\oplus h_k(f^{-1}_t(y_i))$; the receiver outputs $c_\sigma\oplus h_k(x)$.
--
--   Then for all key-generation coins and all receiver coins $(x,y')$, the receiver outputs $b_\sigma$.
-- source:
--   Even–Goldreich–Lempel 1985, https://doi.org/10.1145/3812.3818; Goldreich, Foundations of Cryptography Vol. 2, §7.3.2, Construction 7.3.6 and Proposition 7.3.7

import Definitions.hex_6d.hex_b6.Def_CityOT

namespace CityOT

/-- **EGL correctness.** If the trapdoor permutation inverts correctly, the honest receiver
with choice `σ` outputs `b_σ`, for all key-generation coins and receiver coins. -/
theorem egl_correct {X : Type} (P : TDP X) (hP : P.Correct) (σ b₀ b₁ : Bool) (g : P.G)
    (x y' : X) : eglOut P σ b₀ b₁ g x y' = if σ then b₁ else b₀ := by sorry

end CityOT
