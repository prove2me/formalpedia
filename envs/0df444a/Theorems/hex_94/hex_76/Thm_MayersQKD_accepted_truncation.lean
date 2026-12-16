-- Prove2me | Theorems.hex_94.hex_76.Thm_MayersQKD_accepted_truncation
-- name    : MayersQKD.accepted_truncation
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T02:21:59.428407+00:00
-- url     : https://prove2.me/theorems/9476333f-53f3-5cfd-986a-8af9a56fae8e
-- title:
--   STRING-QOT — Accepted view weights after projection onto the small sphere
-- statement:
--   In Mayers's STRING-QOT protocol let $N=\lfloor 0.24n\rfloor$, let $\mu$ be any prior on the secret, and write $p(b,v)=2\Pr[\mathrm{Pass},C=1,B=b,V=v]$. Let $\beta$ be the fraction of binary $(r+m)\times N$ matrices $f$ for which some nonzero $y$ satisfies $\mathrm{wt}(y^T f)\le dN$.
--
--   Assume $\gamma>0$, $2\epsilon n\le dN$, and the following bound for every seed $s$. In the committed basis $\hat\theta$, let $P_T$ project onto words within distance $\delta n$ of $\hat w$ on the tested matching positions, and let $P_0$ project onto words at distance strictly greater than $\epsilon n$ on the selected block for $C=1$, with the protocol's convention when selection stops. Assume
--   $$8^{-n}\sum_{\theta,R,\hat w,a}\|M_{s,\hat w}P_T P_0|a\rangle_{\hat\theta}\|^2\le 2^{-4\gamma n}.$$
--   Prove that some common view weight $q$ satisfies
--   $$\sum_{b,v}|p(b,v)-\mu(b)q(v)|\le\beta+3\cdot 2^{-2\gamma n}.$$
--
--   This auxiliary estimate uses the operator argument of Lemma 1. On successful selections with good matrices, replace the input by its projection under $I-P_0$. The resulting compatible-string sum should be independent of the secret by the code distance argument. Keep stopped selections unchanged and discard bad matrices on successful selections. Summing over the final measurement and changing preparation basis gives the assumed squared error bound. Cauchy–Schwarz then controls the cross term. The common weight need not be normalized.
-- source:
--   Derived auxiliary estimate for Mayers, Quantum Key Distribution and String Oblivious Transfer in Noisy Channels, https://arxiv.org/abs/quant-ph/9606003v1, §§5–8, especially Lemma 1.

import Mathlib
import Definitions.hex_e9.hex_13.Def_WildeQIT_FinDist
import Definitions.hex_a3.hex_ab.Def_WildeQIT_binaryEntropy
import Definitions.hex_11.hex_7b.Def_MayersQKD_Bits
import Definitions.hex_7f.hex_b7.Def_MayersQKD_Attack
import Definitions.hex_28.hex_5d.Def_MayersQKD_transcript
import Definitions.hex_b5.hex_02.Def_MayersQKD_testEffect

namespace MayersQKD

open Classical MayersBC in
theorem accepted_truncation (n r m : ℕ) (δ ε γ d : ℝ)
    (A : Attack n r m) (prior : WildeQIT.FinDist (Bits m))
    (hγ : 0 < γ) (hd : 2 * (ε * n) ≤ d * blockLen n)
    (hp : ∀ s : A.Seed, (∑ θ : Bases n, ∑ R : Finset (Fin n), ∑ w : Bits n,
      (1/8:ℝ)^n * ∑ a : Bits n, ‖A.M s w (proj true (A.commit s) w
        (T0 θ (A.commit s) ∩ R) (δ*n) (P0 A ε s w R θ true
          (bb84State (A.commit s) a)))‖^2) ≤ (2:ℝ)^(-(4*γ*n))) :
    let p := fun (b : Bits m) (v : View A) =>
      2 * mass (jointWeight A δ prior) (fun ω =>
        (runPass A δ ω.2.1 ω.2.2 ∧ ω.1 = true) ∧ ω.2.2.1 = b ∧ viewOf A δ ω = v)
    ∃ q : View A → ℝ, (∑ b, ∑ v, |p b v - prior.prob b * q v|) ≤
    ((Finset.univ.filter fun f : HashMatrix r m (blockLen n) =>
        ∃ y : Fin r ⊕ Fin m → ZMod 2, y ≠ 0 ∧ (hammingNorm (Matrix.vecMul y f) : ℝ) ≤ d * (blockLen n)).card : ℝ) /
      (2 : ℝ) ^ ((r + m) * (blockLen n)) + 3 * (2:ℝ)^(-(2*γ*n)) := by sorry

end MayersQKD
