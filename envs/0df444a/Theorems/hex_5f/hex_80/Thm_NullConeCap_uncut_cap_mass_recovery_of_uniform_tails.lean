-- Prove2me | Theorems.hex_5f.hex_80.Thm_NullConeCap_uncut_cap_mass_recovery_of_uniform_tails
-- name    : NullConeCap.uncut_cap_mass_recovery_of_uniform_tails
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T03:11:06.179926+00:00
-- url     : https://prove2.me/theorems/5f803c6f-34af-4a00-9185-3e96e0b83786
-- title:
--   Eq. (5.38) — Recovery of independently normalized uncut cap mass
-- statement:
--   Use a common regulator in a complex inner-product space. The direct cap vectors converge to $\psi$ in norm. At each stage, only finitely many regulated columns are nonzero, and each fixed column converges in norm to $u_i$. The difference between the independently obtained squared direct-cap norm and the total squared mass of the stage columns tends to zero. Suppose also that for every positive tolerance there is a fixed finite cycle cut whose complement carries at most that tolerance of the stage column mass at all sufficiently late stages. Prove that the exact squared column masses, summed over the increasing finite cycle cuts, converge to the independently normalized mass $\|\psi\|^2$.
-- source:
--   Regulator mass-recovery criterion for Venkatesa Chandrasekaran, An algebraic quantization of gravity from the null cone, arXiv:2611.34924v1, the reflected mass in Eqs. (5.31), (D.22), and the uncut normalization in Fig. 30 and Eq. (5.38). https://arxiv.org/html/2611.34924v1#S5.E38

import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Filter.AtTopBot.Finset

open Filter
open scoped InnerProductSpace Topology BigOperators

theorem NullConeCap.uncut_cap_mass_recovery_of_uniform_tails
    {R ι Cycle H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [DecidableEq ι] {F : Filter R} [F.NeBot]
    (cut : Finset Cycle → Finset ι) (support : R → Finset ι)
    (direct : R → H) (regulated : R → ι → H) (ψ : H) (column : ι → H)
    (cut_mono : Monotone cut)
    (direct_limit : Tendsto direct F (𝓝 ψ))
    (column_limit : ∀ i, Tendsto (fun r => regulated r i) F (𝓝 (column i)))
    (zero_outside : ∀ r i, i ∉ support r → regulated r i = 0)
    (mass_defect : Tendsto (fun r =>
      ‖direct r‖ ^ 2 - ∑ i ∈ support r, ‖regulated r i‖ ^ 2) F (𝓝 0))
    (uniform_tail : ∀ ε : ℝ, 0 < ε → ∃ P : Finset Cycle,
      ∀ᶠ r in F, ∑ i ∈ (support r \ cut P), ‖regulated r i‖ ^ 2 ≤ ε) :
    Tendsto (fun P => ∑ i ∈ cut P, ‖column i‖ ^ 2) atTop (𝓝 (‖ψ‖ ^ 2)) := by sorry
