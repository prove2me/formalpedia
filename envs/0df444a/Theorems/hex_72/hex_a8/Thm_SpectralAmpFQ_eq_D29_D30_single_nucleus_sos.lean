-- Prove2me | Theorems.hex_72.hex_a8.Thm_SpectralAmpFQ_eq_D29_D30_single_nucleus_sos
-- name    : SpectralAmpFQ.eq_D29_D30_single_nucleus_sos
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:09.506389+00:00
-- url     : https://prove2.me/theorems/72a85df1-7fd1-5985-bfff-1afa252581ea
-- title:
--   Eqs. (D29)-(D30): $\sum A_{\nu,w}^\dagger A_{\nu,w}+\sum Y_\nu^\dagger Y_\nu=H^{(0)}+\beta^{(0)}$, $\beta^{(0)}=\Theta(\Omega\Delta^{-3})$ (corrected: sign of $A_{\nu,w}$ in (D21))
-- statement:
--   One electron and one nucleus of charge $Z$. For every odd $N^{1/3}$, every $\Omega>0$ and every real $Z$, with the sign-corrected $A_{\nu,w}=T_w/\sqrt{|G_0|}+\sqrt{|G_0|}\,U_{\nu,w}$,
--   $$\sum_{w\in\{x,y,z\}}\sum_{\nu\in G_0}A_{\nu,w}^\dagger A_{\nu,w}+\sum_{\nu\in G_0}Y_\nu^\dagger Y_\nu=H^{(0)}+\beta^{(0)}\mathbb I,\qquad\beta^{(0)}=|G_0|\frac{32\pi^2Z^2}{\Omega^2}\sum_{\nu\in G_0}\frac1{\|k_\nu\|^6}.$$
--   Moreover there are universal constants $0<c_1\le c_2$ with $c_1Z^2\Omega\Delta^{-3}\le\beta^{(0)}\le c_2Z^2\Omega\Delta^{-3}$ for every odd $N^{1/3}\ge3$ and $\Omega>0$, i.e. $\beta^{(0)}=\Theta(\Omega\Delta^{-3})$ at fixed $Z$. The paper's fixed-density form $\Theta(\eta\Delta^{-3})$ is the substitution $\Omega\propto\eta$.
--
--   With the printed sign of (D21), $A_{\nu,w}=T_w/\sqrt{|G_0|}-\sqrt{|G_0|}U_{\nu,w}$, the left side equals $T^{(0)}-U^{(0)}+\beta^{(0)}\mathbb I$ instead. Counterexample to the printed statement: $N^{1/3}=3$, $\Omega=2.7$, $Z=1.3$, where the max-entry residual against $H^{(0)}+\beta^{(0)}\mathbb I$ is $0.594$ (and $6\cdot10^{-14}$ with the corrected sign).
--
--   Differences from the source:
--   - correction: (D21) A_{ν,w} = (1/√|G₀|)T_w − √|G₀| U_{ν,w}, and (D29) Σ A†A + Σ Y†Y = H + β^{(0)} → A_{ν,w} = (1/√|G₀|)T_w + √|G₀| U_{ν,w}, with the identity for H^{(0)} = T^{(0)} + U^{(0)}; β^{(0)} unchanged; reason: with k_{p−ν} = k_p − k_ν one gets k_ν·k_{p−ν} − k_ν·k_p = −‖k_ν‖² (the page states +‖k_ν‖² after (D26)), so Σ_{w,ν}(T_w†U_{ν,w} + U_{ν,w}†T_w) = +U^{(0)}, not −U^{(0)} as (D25)-(D26) claim; with the printed sign the left side of (D29) equals T^{(0)} − U^{(0)} + β^{(0)}I; counterexample to the printed statement: N^{1/3} = 3, Ω = 2.7, Z = 1.3, max-entry residual 0.594 (corrected: 6·10^{-14}); excluded cases: none
--   - reading: "H" in (D29) → H^{(0)} of (D16); reason: the single-electron single-nucleus Hamiltonian of this paragraph
--   - reading: β^{(0)} = Θ(Ω∆^{-3}) as ∆ → 0 at fixed Z; Θ(η∆^{-3}) at fixed density → ∃ universal c₁, c₂ > 0 with c₁Z²Ω∆^{-3} ≤ β^{(0)} ≤ c₂Z²Ω∆^{-3} for every odd N^{1/3} ≥ 3 and Ω > 0; the fixed-density form is not restated; reason: uniform Θ with the Z²-dependence made explicit; N^{1/3} ≥ 3 excludes only N^{1/3} = 1, where G₀ = ∅ and β^{(0)} = 0; the fixed-density form is the substitution Ω = η/ρ
--   - generalization: Z the (positive) nuclear charge → Z any real; reason: the identity and the bounds use only Z²; specializes to Z > 0
-- source:
--   arXiv:2607.15358v1, Eqs. (D29)-(D30) (single-nucleus SOS of T + U, Appendix D.2), p. 35

import Mathlib
import Definitions.hex_6a.hex_6e.Def_SpectralAmpFQ_AppendixD

set_option autoImplicit false

open scoped Matrix ComplexOrder

noncomputable section

namespace SpectralAmpFQ

/-- Eqs. (D29)-(D30) (arXiv:2607.15358v1, Appendix D.2, p. 35), single electron and single nucleus
of charge `Z`, sign-corrected. For every odd `N^{1/3}` and `Ω > 0`, with
`A_{ν,w} = T_w/√|G₀| + √|G₀| U_{ν,w}` (the printed (D21) has `-`, which yields `T^{(0)} - U^{(0)}`):
`Σ_w Σ_{ν ∈ G₀} A_{ν,w}† A_{ν,w} + Σ_{ν ∈ G₀} Y_ν† Y_ν = H^{(0)} + β^{(0)} I`,
`β^{(0)} = |G₀| (32π²Z²/Ω²) Σ_ν ‖k_ν‖⁻⁶`; and `β^{(0)} = Θ(Z² Ω Δ⁻³)` for `N^{1/3} ≥ 3`, with
universal constants. -/
theorem eq_D29_D30_single_nucleus_sos :
    (∀ n : ℕ, Odd n → ∀ Ω : ℝ, 0 < Ω → ∀ Z : ℝ,
      (∑ w : Fin 3, ∑ ν ∈ gridG0 n, (Avw n Ω Z ν w)ᴴ * Avw n Ω Z ν w)
          + (∑ ν ∈ gridG0 n, (Ynu n Ω Z ν)ᴴ * Ynu n Ω Z ν) =
        H0 n Ω Z + ((beta0 n Ω Z : ℝ) : ℂ) • (1 : Matrix ↥(gridG n) ↥(gridG n) ℂ)) ∧
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ n : ℕ, Odd n → 3 ≤ n → ∀ Ω : ℝ, 0 < Ω → ∀ Z : ℝ,
      c₁ * Z ^ 2 * Ω * invSpacing n Ω ^ 3 ≤ beta0 n Ω Z ∧
        beta0 n Ω Z ≤ c₂ * Z ^ 2 * Ω * invSpacing n Ω ^ 3 := by sorry

end SpectralAmpFQ
