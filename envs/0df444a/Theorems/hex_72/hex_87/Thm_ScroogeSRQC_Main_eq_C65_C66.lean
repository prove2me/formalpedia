-- Prove2me | Theorems.hex_72.hex_87.Thm_ScroogeSRQC_Main_eq_C65_C66
-- name    : ScroogeSRQC.Main.eq_C65_C66
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:33:11.355138+00:00
-- url     : https://prove2.me/theorems/72870fc3-3c2d-5374-81e9-207f26c23901
-- title:
--   Appendix C 4, Eqs. (C65)–(C66) — diagonal frame potentials control the relative error of moments of random diagonal observables
-- statement:
--   Let $\mathcal E$ be an ensemble of pure $n$-qubit stabilizer states with average state $\mathbb E_{\psi\sim\mathcal E}|\psi\rangle\langle\psi|=\rho$ (a mixed stabilizer state), and let $\mathcal D_\rho$ be the stabilizer Scrooge ensemble. Let $t\le3$ and $\varepsilon\ge0$ with
--   $$\Big|\frac{\mathrm{DFP}^{(t)}(\mathcal E)}{\mathrm{DFP}^{(t)}(\mathcal D_\rho)}-1\Big|\le\varepsilon.\tag{C65}$$
--   Choose a random diagonal observable $O=|x_1,\dots,x_t\rangle\langle x_1,\dots,x_t|$ with the $x_i$ independent and uniform on the bitstrings with $\langle x_i|\rho|x_i\rangle\neq0$. Then, with probability at least $1-\varepsilon'$,
--   $$\big|\chi^{(t)}_{\mathcal E}(O)-\chi^{(t)}_{\mathcal D_\rho}(O)\big|\le\varepsilon'\,\chi^{(t)}_{\mathcal D_\rho}(O),\qquad\varepsilon'=\Big((t!)^2\big(\varepsilon+2(t!)^2\,2^{-S(\rho)}\big)\Big)^{1/3}\le\big((t!)^2\varepsilon\big)^{1/3}+2^{-\Omega(S(\rho))},\tag{C66}$$
--   where $S(\rho)$ is the von Neumann entropy (in bits).
--
--   This justifies using the single scalar $\mathrm{DFP}^{(t)}$ as a numerical test of the stabilizer Scrooge Hypothesis for typical diagonal observables.
--
--   Differences from the source:
--   - reading: ε′ ≤ ((t!)²ε)^{1/3} + 2^{−Ω(S(ρ))} → the explicit ε′ = ((t!)²(ε + 2(t!)²2^{−S(ρ)}))^{1/3} of the proof (η with δ_ρ = (t!)²d^{−1}, d = 2^{S(ρ)}, PDF pp. 51–52); reason: this ε′ satisfies the printed bound (subadditivity of the cube root) and pins the Ω-term
--   - reading: 'ε′-close in relative error … with probability 1 − ε′' (PDF p. 50; PDF p. 48 says 'with probability at most 1 − ε′') → with probability at least 1 − ε′; reason: the proof bounds the failure probability by ε′ ((C73), (C75)); 'at most' on PDF p. 48 is a typo
--   - encoding: an ensemble E of pure stabilizer states → a finitely supported probability weight on stabilizer projectors with Σ E(P) P = ρ; reason: stabilizer ensembles are discrete; states up to phase
--   - reading: ρ the average state of E, 'D_ρ the stabilizer Scrooge ensemble with the same average state ρ' → ρ additionally assumed to be a mixed stabilizer state; reason: D_ρ (Definition 2, PDF p. 33) is defined only for mixed stabilizer states, so the statement presupposes it; an average of stabilizer states need not be one
-- source:
--   Y. Liu, M. McGinley, T. Schuster, D. Gosset, Conditional dependence and Scrooge ensembles in shallow random quantum circuits, arXiv:2608.12255v1, Appendix C 4, PDF p. 50, Eqs. (C65)–(C66); proof PDF pp. 50–52, Eqs. (C67)–(C82)

import Mathlib
import Definitions.hex_17.hex_17.Def_ScroogeSRQC_Main_Basic
import Definitions.hex_fa.hex_c0.Def_ScroogeSRQC_Main_Stabilizer
import Definitions.hex_20.hex_da.Def_ScroogeSRQC_Main_DFP

noncomputable section

namespace ScroogeSRQC.Main

open Matrix

/-- **Appendix C 4, Eqs. (C65)–(C66)** (arXiv:2608.12255v1, PDF p. 50; proof PDF pp. 50–52). Let
`E` be an ensemble of pure `n`-qubit stabilizer states with average state `ρ` (a mixed
stabilizer state), and let `D_ρ` be the stabilizer Scrooge ensemble. Let `t ≤ 3` and `ε ≥ 0`
with `|DFP^{(t)}(E)/DFP^{(t)}(D_ρ) - 1| ≤ ε`. For a random diagonal observable
`O = |x₁, …, x_t⟩⟨x₁, …, x_t|`, the `x_i` independent and uniform on the bitstrings with
`⟨x_i|ρ|x_i⟩ ≠ 0`, the moments `χ^{(t)}_E(O)` and `χ^{(t)}_{D_ρ}(O)` are `ε'`-close in relative
error with probability at least `1 - ε'`, where
`ε' = ((t!)² (ε + 2 (t!)² 2^{-S(ρ)}))^{1/3} ≤ ((t!)² ε)^{1/3} + 2^{-Ω(S(ρ))}`. -/
theorem eq_C65_C66 {Q : Type} [Fintype Q] [DecidableEq Q] (ρ : Matrix (Q → Bool) (Q → Bool) ℂ)
    (hρ : IsMixedStab ρ) (E : Matrix (Q → Bool) (Q → Bool) ℂ → ℝ)
    (hEnn : ∀ P, 0 ≤ E P) (hEfin : (Function.support E).Finite) (hEsum : ∑ᶠ P, E P = 1)
    (hEstab : ∀ P, E P ≠ 0 → P ∈ stabProjSet Q) (hEavg : ∑ᶠ P, (E P : ℂ) • P = ρ)
    (t : ℕ) (ht : t ≤ 3) (ε : ℝ) (hε : 0 ≤ ε)
    (hdfp : |dfp t E / dfp t (stabScrooge ρ) - 1| ≤ ε) :
    let ε' : ℝ := ((t.factorial : ℝ) ^ 2 *
      (ε + 2 * (t.factorial : ℝ) ^ 2 * (2 : ℝ) ^ (-vonNeumann ρ))) ^ ((1 : ℝ) / 3)
    1 - ε' ≤ probDiagObs t ρ (fun xs =>
      |diagMoment E xs - diagMoment (stabScrooge ρ) xs| ≤ ε' * diagMoment (stabScrooge ρ) xs) := by sorry

end ScroogeSRQC.Main
