-- Prove2me | Theorems.hex_c3.hex_1a.Thm_AdessoEoF_lemma_S3
-- name    : AdessoEoF.lemma_S3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:13:42.578317+00:00
-- url     : https://prove2.me/theorems/c31a3a35-b68c-537c-a857-234cec35f3ee
-- title:
--   Lemma S3 — two-mode canonical form $V_q+N_{t,u,v}$ of an entangled covariance matrix
-- statement:
--   For every entangled two-mode covariance matrix $V$, after exchanging the parties if necessary, there exist local symplectic matrices $S_A,S_B\in Sp(2,\mathbb R)$, parameters $0<q\le t\le1$ and $u,v\ge0$ such that
--
--   $$
--   (S_A\oplus S_B)\,V\,(S_A\oplus S_B)^{\mathsf T}=V_q+N_{t,u,v},
--   $$
--
--   with $V_q$ the TMSV covariance matrix (Eq. (S65)) and $N_{t,u,v}$ the rank-$\le2$ noise of Eq. (S66), $t=\tan\theta$, $0<\theta\le\pi/4$.
--
--   Differences from the source:
--   - reading: an entangled (non-separable) two-mode Gaussian state / covariance matrix → $V$ is not $\ge\gamma_A\oplus\gamma_B$ for any physical single-mode covariance matrices (Werner–Wolf criterion); reason: the paper fixes no criterion; Werner–Wolf characterizes separability of Gaussian states
--   - encoding: after exchanging the parties if necessary → an existential Boolean selecting $V$ or its party-exchanged form; reason: same content
--   - encoding: $t=\tan\theta$, $0<\theta\le\pi/4$ → $\theta=\arctan t$, $0<t\le1$; reason: bijective reparametrization
-- source:
--   G. Adesso, Optimality of Gaussian Entanglement of Formation, arXiv:2608.01909v3, Lemma S3, p. 10, Eqs. (S64)-(S66)

import Mathlib
import Definitions.hex_4b.hex_7a.Def_AdessoEoF_Gaussian

open Matrix

namespace AdessoEoF

/-- **Lemma S3 (two-mode canonical form).** arXiv:2608.01909v3, Lemma S3, p. 10, Eqs. (S64)–(S66).
For every entangled two-mode covariance matrix `V`, after exchanging the parties if necessary,
there are local symplectic matrices `S_A, S_B ∈ Sp(2, ℝ)`, parameters `0 < q ≤ t ≤ 1` and
`u, v ≥ 0` with `(S_A ⊕ S_B) V (S_A ⊕ S_B)ᵀ = V_q + N_{t,u,v}`. -/
theorem lemma_S3 (V : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) (hV : IsPhysicalCM Ω2 V)
    (hent : ¬ IsSepCM2 V) :
    ∃ (swap : Bool) (SA SB : Matrix (Fin 2) (Fin 2) ℝ) (q t u v : ℝ),
      IsSp2 SA ∧ IsSp2 SB ∧ 0 < q ∧ q ≤ t ∧ t ≤ 1 ∧ 0 ≤ u ∧ 0 ≤ v ∧
      localSymp SA SB * (if swap then swapCM V else V) * (localSymp SA SB)ᵀ =
        Vq q + Nnoise t u v := by sorry

end AdessoEoF
