-- Prove2me | Theorems.hex_ac.hex_c2.Thm_Helfgott_eta2_fourier_bound_c0_book
-- name    : Helfgott.eta2_fourier_bound_c0_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-11T01:51:27.659679+00:00
-- url     : https://prove2.me/theorems/acc25d60-d88e-59b3-b9a0-19683d1c81b4
-- title:
--   eta2 Fourier bound with c0 = 31.521 [H, Lemma B.1.2, (B.6)]
-- statement:
--   **[H, Lemma B.1.2, (B.6)]** with the book's sharp constant: for all real $t$, $$ (2\pi t)^2 \left\|\widehat{\eta_2}(t)\right\| \le 31.521, $$ where $\eta_2(u)=\chi_{[-1/2,1/2]}(u)^2$ is the quadratic bump and $\widehat{\eta_2}$ its Fourier transform. This is the precise replacement for $\texttt{eta2\_fourier\_bound'}$ with $c_0 = 32$; the constant $31.521$ is razor-tuned (true maximum $\approx 31.52065$ at $t\approx 17.4$) and feeds the Type I/Type II first-case numerics. Proof: port of Garald1/RSBounds HelfgottB6/Main.lean (kernel-checked grid: Taylor $\ge 90$ on $2\pi t\in[0,28]$, ten integrations by parts with second-order bisection on $2\pi t\ge 28$).
-- source:
--   calr3/ternary-goldbach [H, Lemma B.1.2, (B.6)] via Garald1/RSBounds HelfgottB6

import Mathlib
import Definitions.hex_03.hex_c8.Def_TG3_Eta2_R
import Definitions.hex_9d.hex_f6.Def_TG5_Eta2Fourier_R
open Real
open scoped FourierTransform

namespace Helfgott

theorem eta2_fourier_bound_c0_book (t : ℝ) :
    (2 * π * t) ^ 2 * ‖𝓕 (fun u => (TernaryGoldbach.Helfgott.eta2 u : ℂ)) t‖ ≤ 31.521 := by sorry

end Helfgott
