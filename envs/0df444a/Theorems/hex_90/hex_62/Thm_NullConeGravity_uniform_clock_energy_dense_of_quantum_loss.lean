-- Prove2me | Theorems.hex_90.hex_62.Thm_NullConeGravity_uniform_clock_energy_dense_of_quantum_loss
-- name    : NullConeGravity.uniform_clock_energy_dense_of_quantum_loss
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-27T22:55:20.200903+00:00
-- url     : https://prove2.me/theorems/90626ce6-641a-4a84-b548-83da5c3e30a7
-- title:
--   Conditional density of states with uniformly bounded gravitational clock energy
-- statement:
--   In the fixed-area sector $\mathcal K_{\mathscr A}$ with positive corner area and $0\le\epsilon<1$, write $Q_c$ for the gravitational clock form at focusing cutoff $c$ on $\operatorname{ran} a^{1/2}$. The sector carries the occupation Hilbert basis of Eq. (4.10a). Take normalized nearby displaced Gaussians $\Omega_\alpha$ whose finite differences approximate every occupation vector as in Eq. (C.17). At scale $L=j+1$ and focusing cutoff $k$, write $r_{\alpha,j,k}=L(L+\widehat{\bar u}_{*}(k))^{-1}\Omega_\alpha$ for the finite-cutoff variational resolvent vector of Eqs. (5.5) and (C.12). The Lean statement specifies this vector by the exact completing-square identity for all trial vectors.
--
--   Assume the following exact quantum overlap estimate for each such displacement, including the undisplaced state:
--   $$\lim_{j\to\infty}\sup_{k\in\mathbb N}\left(1-\operatorname{Re}\langle\Omega_\alpha,r_{\alpha,j,k}\rangle\right)=0.$$
--   The supremum takes the increasing focusing cutoff first at fixed $L$. This is the missing physical estimate for the noncommuting quantum clock. Eq. (5.16) and footnote 18 describe the use of the classical tail bound for this matrix element as heuristic.
--
--   Then the vectors $x$ in $\operatorname{ran}a^{1/2}$ for which there exists a finite $B_x$ with $Q_c[x]\le B_x$ for every real $c\ge0$ are norm-dense in $\mathcal K_{\mathscr A}$. The bound may depend on $x$. The conclusion gives density for the limiting clock form in Appendix C.2.
-- source:
--   Venkatesa Chandrasekaran, An algebraic quantization of gravity from the null cone, arXiv:2611.34924v1, Eq. (4.10a), §5.1 Eqs. (5.5)–(5.7) and (5.16) with footnote 18, Appendix C.2 Eqs. (C.11)–(C.17). https://arxiv.org/html/2611.34924v1#A3.E17

import Definitions.hex_fd.hex_82.Def_NullConeGravity_cutoffClockForm
import Mathlib.Analysis.InnerProductSpace.l2Space

open MeasureTheory Set Filter NullConeGravity
open scoped Topology

theorem NullConeGravity.uniform_clock_energy_dense_of_quantum_loss
    {Y H U I : Type*} [MeasurableSpace Y] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {μ : Measure Y} [IsFiniteMeasure μ]
    {ε : ℝ} (D : FixedAreaClockSector μ ε H) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (occupation : HilbertBasis I ℂ H) (Ω : U → H) (normalized : ∀ a, ‖Ω a‖ = 1)
    (fock_differences : ∀ i : I, ∃ coeff : ℕ → U →₀ ℂ,
      Tendsto (fun n => (coeff n).sum (fun a z => z • Ω a)) atTop (𝓝 (occupation i)))
    (r : U → ℕ → ℕ → D.formDomain)
    (cutoff_resolvent : ∀ (a : U) (j k : ℕ) (y : D.formDomain),
      ‖(y : H) - Ω a‖ ^ 2 + cutoffClockForm D (k : ℝ) y / ((j : ℝ) + 1) =
        (1 - (inner ℂ (Ω a) (r a j k : H)).re) + ‖(y : H) - (r a j k : H)‖ ^ 2 +
          cutoffClockForm D (k : ℝ) (y - r a j k) / ((j : ℝ) + 1))
    (quantum_loss : ∀ a, Tendsto
      (fun j : ℕ => ⨆ k : ℕ, 1 - (inner ℂ (Ω a) (r a j k : H)).re) atTop (𝓝 0)) :
    Dense {v : H | ∃ x : D.formDomain, (x : H) = v ∧
      ∃ B : ℝ, ∀ c : ℝ, 0 ≤ c → cutoffClockForm D c x ≤ B} := by sorry
