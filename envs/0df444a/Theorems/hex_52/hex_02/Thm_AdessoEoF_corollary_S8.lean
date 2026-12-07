-- Prove2me | Theorems.hex_52.hex_02.Thm_AdessoEoF_corollary_S8
-- name    : AdessoEoF.corollary_S8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:15:25.384514+00:00
-- url     : https://prove2.me/theorems/5202e30e-7481-53b2-b320-c4d181aea735
-- title:
--   Corollary S8 — entanglement cost of thermal-loss, thermal-amplifier and additive-noise channels
-- statement:
--   Let $\mathcal N$ be a thermal-loss channel $L_{\eta,N_B}$ ($0<\eta<1$), a thermal amplifier $A_{G,N_B}$ ($G>1$), $N_B\ge0$, or an additive-noise channel $T_\xi$ ($\xi>0$), and
--
--   $$
--   \delta_{\mathcal N}=\frac{|1-\sqrt\tau|}{1+\sqrt\tau}\big(\sqrt{N_B+1}+\sqrt{N_B}\big)^2
--   $$
--
--   with $\tau=\eta$ or $G$, and $\delta_{\mathcal N}=\xi$ for $T_\xi$. Then
--
--   1. if $0<\delta_{\mathcal N}<1$:
--   $$
--   E_C(\mathcal N)=E_C^{(p)}(\mathcal N)=\sup_{N_S\ge0}E_F(\sigma_{\mathcal N}(N_S))=g\Big(\frac{(1-\delta_{\mathcal N})^2}{4\delta_{\mathcal N}}\Big);
--   $$
--   2. if $\delta_{\mathcal N}\ge1$, the three quantities $E_C(\mathcal N)$, $E_C^{(p)}(\mathcal N)$, $\sup_{N_S}E_F(\sigma_{\mathcal N}(N_S))$ are zero;
--   3. the identity channel ($\delta=0$) has infinite cost.
--
--   $E_C$ and $E_C^{(p)}$ are the sequential and parallel LOCC channel-simulation costs of Wilde (nats per use).
--
--   Differences from the source:
--   - reading: $E_F$ as the infimum over pure-state decompositions $\rho=\sum_j p_j|\psi_j\rangle\langle\psi_j|$ (Eq. (1)); Sec. S2 also mentions decompositions by probability measures → infimum over countable decompositions (indexed by $\mathbb N$, components arbitrary unit vectors), valued in $[0,\infty]$; reason: Eq. (1) is the definition the paper states; finite ensembles are padded with zero weights
--   - encoding: the channels by their Stinespring dilations with a thermal environment, and additive Gaussian noise → the phase-insensitive channel with $\mathcal N^\dagger(D(\alpha))=e^{-y|\alpha|^2}D(\sqrt\tau\alpha)$, characterized through characteristic functions; reason: the dilations act on characteristic functions exactly this way; a trace-class operator is determined by its characteristic function
--   - reading: LOCC (Ref. [23]) → finite-round LOCC protocols with instruments whose outcomes lie in a standard Borel space (embedded in $\mathbb R$), on fixed separable workspaces; reason: the operational class used by Ref. [23]; separable workspaces host any intermediate system
--   - encoding: diamond-norm error and adaptive sequential tests → supremum of the trace distance over inputs with a reference $\cong A^n$, and over discriminators with memory $\ell^2(\mathbb N)$ and arbitrary channels between rounds; reason: a reference isomorphic to the input suffices by purification; any separable memory embeds in $\ell^2(\mathbb N)$
--   - reading: the identity-channel endpoint has infinite cost → $E_C(\mathrm{id})=E_C^{(p)}(\mathrm{id})=\sup_{N_S}E_F(\sigma_{\mathrm{id}}(N_S))=\infty$; reason: the proof derives infinite unrestricted cost from $E_F(\psi_{N_S})=g(N_S)\to\infty$ and the parallel lower bound
-- source:
--   G. Adesso, Optimality of Gaussian Entanglement of Formation, arXiv:2608.01909v3, Corollary S8, p. 16, Eqs. (S107)-(S109)

import Mathlib
import Definitions.hex_e5.hex_85.Def_AdessoEoF_Scalars
import Definitions.hex_b2.hex_28.Def_AdessoEoF_Channels

open scoped ENNReal

namespace AdessoEoF

/-- **Corollary S8 (entanglement cost of bosonic Gaussian channels).** arXiv:2608.01909v3,
Corollary S8, p. 16, Eqs. (S108)–(S109). For `𝒩` a thermal-loss channel `L_{η,N_B}`
(`0 < η < 1`), a thermal amplifier `A_{G,N_B}` (`G > 1`), `N_B ≥ 0`, or an additive-noise channel
`T_ξ` (`ξ > 0`), with `δ_𝒩` of Eq. (S109):
1. if `0 < δ_𝒩 < 1`, then
   `E_C(𝒩) = E_C^{(p)}(𝒩) = sup_{N_S ≥ 0} E_F(σ_𝒩(N_S)) = g((1 − δ_𝒩)²/(4δ_𝒩))`;
2. if `δ_𝒩 ≥ 1`, then `E_C(𝒩) = E_C^{(p)}(𝒩) = sup_{N_S ≥ 0} E_F(σ_𝒩(N_S)) = 0`;
3. the identity channel (`δ = 0`) has infinite cost: `E_C(id) = E_C^{(p)}(id) =
   sup_{N_S ≥ 0} E_F(σ_id(N_S)) = ∞`.
`E_C` is the sequential (adaptive) and `E_C^{(p)}` the parallel LOCC channel-simulation cost of
Ref. [23], in nats per use. -/
theorem corollary_S8 :
    (∀ N : GChan, N.valid →
      (0 < N.delta → N.delta < 1 →
        ECseq N.tau N.yAdd = ECpar N.tau N.yAdd ∧
        ECpar N.tau N.yAdd = (⨆ (NS : ℝ) (_ : 0 ≤ NS), EF (sigmaN N.tau N.yAdd NS)) ∧
        (⨆ (NS : ℝ) (_ : 0 ≤ NS), EF (sigmaN N.tau N.yAdd NS)) =
          ENNReal.ofReal (gFun ((1 - N.delta) ^ 2 / (4 * N.delta)))) ∧
      (1 ≤ N.delta →
        ECseq N.tau N.yAdd = 0 ∧ ECpar N.tau N.yAdd = 0 ∧
        (⨆ (NS : ℝ) (_ : 0 ≤ NS), EF (sigmaN N.tau N.yAdd NS)) = 0)) ∧
    (ECseq 1 0 = ⊤ ∧ ECpar 1 0 = ⊤ ∧ (⨆ (NS : ℝ) (_ : 0 ≤ NS), EF (sigmaN 1 0 NS)) = ⊤) := by sorry

end AdessoEoF
