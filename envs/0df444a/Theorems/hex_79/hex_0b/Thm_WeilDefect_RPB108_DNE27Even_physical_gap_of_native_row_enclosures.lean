-- Prove2me | Theorems.hex_79.hex_0b.Thm_WeilDefect_RPB108_DNE27Even_physical_gap_of_native_row_enclosures
-- name    : WeilDefect.RPB108.DNE27Even.physical_gap_of_native_row_enclosures
-- status  : Proved
-- author  : @waitingintime
-- created : 2026-10-11T04:27:24.618889+00:00
-- url     : https://prove2.me/theorems/790b0395-b8f3-4cf5-936a-f1a9b09baf68
-- title:
--   DNE27 even — Physical gap with native pairing derived
-- statement:
--   For real $3\times3$ matrices, write $Q_V(w)=\sum_{i,j}V_{ij}\operatorname{Re}(\overline{w_i}w_j)$, and define $Q_G$ likewise. Use the unchanged exact even DNE27 rational data. Indices $i,j$ range over $0,1,2$. Let $s_i$ be the retained column scales, $D$ the native-dual square, $R$ the retained lower coefficient, $\ell_i,u_i$ the native row lower and upper entries, and $a_i$ supplied real row entries. For $z\in\mathbb C^4$, put $w_i=s_i z_{i+1}$ and $P_a(z)=\sum_i(s_i a_i)z_{i+1}$. All native matrix enclosures mean the nine entrywise inequalities $V^-_{ij}\le V_{ij}\le V^+_{ij}$; source enclosures mean $G^-_{ij}\le G_{ij}\le G^+_{ij}$. Put $k=11/25$ and $C=b_0^{\mathrm{raw}}/k^2$, with $b_0^{\mathrm{raw}}$ the exact raw low source-square datum. Let $E$ be a complex normed space (an inner-product space for the realized-source theorem), $T:E\to E$ continuous and complex-linear, $x_i,\sigma_i\in E$ for $i=0,1,2,3$, $z\in\mathbb C^4$, $h\in E$, and $e\in\mathbb R$. Assume $\|T\|\le1/k$, $\|x_i\|\le n_i$ and $\|\sigma_i\|^2\le b_i$ for the exact native mass and source-square data, both complete matrix enclosures, and $\ell_i\le a_i\le u_i$ for all native row entries. Write $N$ for the low native coefficient and $\delta=4/10^{36}$. Let $q\in\mathbb C$. In addition to the stated norm, matrix and row hypotheses, assume $|q|^2\le C Q_G(w)$ and $N|z_0|^2-2|z_0||P_a(z)-q|+Q_V(w)+k\|h\|^2\le e$. Then
--
--   $$\delta\left\|\sum_{i=0}^3z_i(x_i-T\sigma_i)+h\right\|^2\le e.$$
--
--   The native pairing and retained-energy estimates are derived. The source pairing-square premise and actual completion remain explicit.
--
--   Approval/restoration note (2026-10-11): The user confirmed approval and merger of Weil PRs #1 and #2. The published source is now included in approved Weil/main at d2b758dfdd01b40887a3cb97524f29013c74c7ba. All 23 RPB108 component modules were checked byte-for-byte against the publication source. The record is restored within its existing conditional/exact-data scope; no original-form attachment or RH claim is added.
-- source:
--   https://github.com/monocap-tech/weil/blob/ada7948cb459fd21d400cd8f2a92e87672e31f2d/WeilDefect/RPB108/DNE27NativePairing.lean#L65-L87; exact native theorem WeilDefect.RPB108.DNE27Even.physical_gap_of_native_row_enclosures. SHA256 281061491fd514610fe97f616372cb64afdb040ed1962333925ee71f3a06cc0f. Rational certificates are distinct from original-form realization attachments and analytic/interval-producer replay.
--
--   Approved source promotion: Weil PR #2 was merged into main at d2b758dfdd01b40887a3cb97524f29013c74c7ba after user approval; source bytes match the original publication pin.

import Mathlib
import Definitions.hex_1a.hex_da.Def_RPB108_DNE27Gram_Even
import Definitions.hex_c7.hex_99.Def_RPB108_DNE27MixedEnergy_Even
import Definitions.hex_22.hex_11.Def_RPB108_DNE27NativePairing_Even
import Definitions.hex_86.hex_e1.Def_RPB108_DNE27Numerics_Even
import Definitions.hex_85.hex_53.Def_RPB108_ThreeGram
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open WeilDefect.RPB108
open WeilDefect.RPB108.DNE27Even

theorem WeilDefect.RPB108.DNE27Even.physical_gap_of_native_row_enclosures {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) (x source : Fin 4 → E)
    (hT : ‖T‖ ≤ 1/highFloor)
    (hx : ∀ i, ‖x i‖ ≤ nativeMass i)
    (hsource : ∀ i, ‖source i‖^2 ≤ sourceSquare i)
    (V G : Fin 3 → Fin 3 → ℝ)
    (hV : ∀ i j, nativeLower i j ≤ V i j ∧ V i j ≤ nativeUpper i j)
    (hG : ∀ i j, gramLower i j ≤ G i j ∧ G i j ≤ gramUpper i j)
    (a : Fin 3 → ℝ)
    (ha : ∀ i, nativePairingLower i ≤ a i ∧ a i ≤ nativePairingUpper i)
    (z : Fin 4 → ℂ) (h : E) (energy : ℝ) (q : ℂ)
    (hq : ‖q‖^2 ≤ (rawSourceSquare 0/highFloor^2)*complexGram G
      (fun i => (gramScales i : ℂ)*z i.succ))
    (hcompletion : nativeLow*‖z 0‖^2-2*‖z 0‖*‖nativePairing a z-q‖+
      complexGram V (fun i => (gramScales i : ℂ)*z i.succ)+
      highFloor*‖h‖^2 ≤ energy) :
    (4/(10^36) : ℝ)*‖(∑ i, z i • (x i-T (source i)))+h‖^2 ≤ energy := by sorry
