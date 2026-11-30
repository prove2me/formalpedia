-- Prove2me | Theorems.hex_77.hex_86.Thm_RGGThreshold_rbh_s
-- name    : RGGThreshold.rbh_s
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:35:34.267128+00:00
-- url     : https://prove2.me/theorems/7786c8aa-59cd-4bbd-8425-0ed0ce5933c0
-- title:
--   Lemma 8.7: the explicit error terms are $O(L^{O(1)}R_{err})$
-- statement:
--   Pure real-number bookkeeping. Let $s=\sqrt n$, $t=1/\sqrt d$, $q=\sqrt p$ (so $p=q^2$), $\ell=\sqrt L$ and $P\ge\max(1,Q,K+2,\ell,P_0)$, and assume $s\ge1$, $t>0$, $s^2t\le1$, $0\le q\le1$, $\ell\ge1$, $10s\ell t\le1$, $K,Q,C_1\ge0$, $E_1\le P_0(s^2t^3+t^2)$ and $E_2s\le P_0(s^2t^3+t^2)$ (together with the identities linking $n,d$ and $s,t,q,\ell$). Then
--   $$\tfrac d4Q\,nE_bT_m+\tfrac d4n^2G_RE_b^2+n\Delta\le 10^{15}P^{30}\big(s^3t^2q+s^5t^3+s^6t^3q^4\big).$$
--   Here $L=\log n$, and the explicit error quantities are: $r=\sqrt d\cdot 10\sqrt{nL}/d$, $\rho=10\sqrt{nL}/d$, $E_1=C_1L^{B_1}(\log d)^{B_1}n/(d\sqrt d)$, $E_2=C_1L^{B_1}(\log d)^{B_1}\sqrt n/(d\sqrt d)$, $\gamma=300Q^4(K+2)r$, $G_R=\gamma(\gamma+2Q)+10(2Q+1)^3r$, $E_b=(1+Q^2)/d+E_2$, $T_m=\big(2Q(K\sqrt{pnL}+p)+Q\cdot 4Q^2(K\sqrt{p^2nL}+2p)\big)/d+E_2\cdot 2QKpn$, $S_U=\frac{\sqrt d}{2}\big(2Q\rho\cdot 3Q^2Kp^2n+E_1\cdot 2QKpn+\gamma(2QKpn(1/\sqrt d+2Q\rho)+nE_1)\big)$, $U_M=\frac{\sqrt d}{2}\big(2Q^3\rho+E_1Q+\gamma(Q(1/\sqrt d+2Q\rho)+E_1)\big)$, $A_b=\frac32Q^2(K+2)p\sqrt{nL}$, $d_m=2Q^2\rho+E_1$, $d_s=E_2+d_m(2Q/\sqrt d+d_m)$, $B_t=\frac34Q^4Kp^2n$, $s_B=(1+2Q^2)/d$ and
--   $$\Delta=2d_s\big((A_b+S_U)^2+2B_t+2U_MS_U\big)+2s_B\big(S_U(2A_b+S_U)+(U_M+Q^2)S_U\big).$$
--   (These are written as `let` bindings in the formal statement.)
-- source:
--   Hunter–Milojević–Sudakov, Distinguishability Threshold for Random Geometric Graphs, arXiv:2607.22480 (held version), Lemma 8.7 (½Var − EY), error bookkeeping

import Mathlib
import Definitions.hex_9d.hex_6b.Def_RGGThreshold_rbtf

open MeasureTheory

namespace RGGThreshold

theorem rbh_s : ∀ (K Q C₁ : ℝ) (B₁ n d : ℕ) (s t q ℓ P P0 : ℝ),
    let p : ℝ := q ^ 2
    let rr : ℝ := Real.sqrt d * (10 * Real.sqrt (n * Real.log n) / d)
    let rho : ℝ := 10 * Real.sqrt (n * Real.log n) / d
    let E1 : ℝ := C₁ * Real.log n ^ B₁ * Real.log d ^ B₁ * n / (d * Real.sqrt d)
    let E2 : ℝ := C₁ * Real.log n ^ B₁ * Real.log d ^ B₁ * Real.sqrt n / (d * Real.sqrt d)
    let gam : ℝ := 300 * Q ^ 4 * (K + 2) * rr
    let GR : ℝ := gam * (gam + 2 * Q) + 10 * (2 * Q + 1) ^ 3 * rr
    let Ebd : ℝ := (1 + Q * Q) / d + E2
    let Tmd : ℝ := (2 * Q * (K * Real.sqrt (p * n * Real.log n) + p) +
      Q * (4 * Q ^ 2 * (K * Real.sqrt (p ^ 2 * n * Real.log n) + 2 * p))) / d +
      E2 * (2 * Q * (K * p * n))
    let SUd : ℝ := Real.sqrt d / 2 * (2 * Q * rho * (3 * Q ^ 2 * (K * p ^ 2 * n)) +
      E1 * (2 * Q * (K * p * n)) +
      gam * (2 * Q * (K * p * n) * (1 / Real.sqrt d + 2 * Q * rho) + n * E1))
    let UMd : ℝ := Real.sqrt d / 2 * (2 * Q * rho * (Q * Q) + E1 * Q +
      gam * (Q * (1 / Real.sqrt d + 2 * Q * rho) + E1))
    let Abd : ℝ := 3 / 2 * Q ^ 2 * (K + 2) * (p * Real.sqrt (n * Real.log n))
    let dmd : ℝ := Q * (2 * Q * rho) + E1
    let dsd : ℝ := E2 + dmd * (2 * Q / Real.sqrt d + dmd)
    let Btd : ℝ := 3 / 4 * Q ^ 4 * (K * p ^ 2 * n)
    let sBd : ℝ := (1 + Q * (2 * Q)) / d
    let Dlt : ℝ := 2 * dsd * ((Abd + SUd) ^ 2 + 2 * Btd + 2 * UMd * SUd) +
      2 * sBd * (SUd * (2 * Abd + SUd) + (UMd + Q ^ 2) * SUd)
    1 ≤ s → 0 < t → s ^ 2 * t ≤ 1 → 0 ≤ q → q ≤ 1 → 1 ≤ ℓ → 10 * s * ℓ * t ≤ 1 →
    0 ≤ K → 0 ≤ Q → 0 ≤ C₁ → Q ≤ P → K + 2 ≤ P → ℓ ≤ P → P0 ≤ P → 1 ≤ P →
    (n : ℝ) = s ^ 2 → Real.sqrt d = 1 / t → (d : ℝ) = 1 / t ^ 2 →
    Real.sqrt (n * Real.log n) = s * ℓ → Real.sqrt (q ^ 2 * n * Real.log n) = q * s * ℓ →
    Real.sqrt ((q ^ 2) ^ 2 * n * Real.log n) = q ^ 2 * s * ℓ →
    E1 ≤ P0 * (s ^ 2 * t ^ 3 + t ^ 2) → E2 * s ≤ P0 * (s ^ 2 * t ^ 3 + t ^ 2) →
    d / 4 * Q * (n * (Ebd * Tmd)) + d / 4 * (n * (n * (GR * Ebd ^ 2))) + n * Dlt ≤
      10 ^ 15 * P ^ 30 * (s ^ 3 * t ^ 2 * q + s ^ 5 * t ^ 3 + s ^ 6 * t ^ 3 * q ^ 4) := by sorry

end RGGThreshold
