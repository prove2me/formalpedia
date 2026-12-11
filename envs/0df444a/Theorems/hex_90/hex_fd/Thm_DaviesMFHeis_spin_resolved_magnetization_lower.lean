-- Prove2me | Theorems.hex_90.hex_fd.Thm_DaviesMFHeis_spin_resolved_magnetization_lower
-- name    : DaviesMFHeis.spin_resolved_magnetization_lower
-- status  : Proved
-- author  : @joaobasso
-- created : 2026-12-10T23:49:02.360318+00:00
-- url     : https://prove2.me/theorems/90fdf8cd-f4b9-571c-b69e-9b56bc9ceb05
-- title:
--   High-temperature coercivity for spin-resolved magnetization
-- statement:
--   At every inverse temperature between zero and two, a spin-dependent linear combination of longitudinal magnetizations has Dirichlet energy at least its squared KMS norm times exp(−2)(2−β)/2985984. The constant works for all positive system sizes and all complex coefficients.
-- source:
--   Basso et al., https://arxiv.org/abs/2607.21798, Section 3.5 and Appendix F. Auxiliary lemma for Propositions 3.19 and 3.20.

import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model
open MFHeisGibbs

namespace DaviesMFHeis

theorem spin_resolved_magnetization_lower (β : ℝ) (hβ₀ : 0 ≤ β) (hβ : β < 2) (n : ℕ) (hn : 1 ≤ n) (o : ℝ → ℂ) :
    let X := Stot n 2 * ∑ s ∈ spins n, o s • Pi n s
    Real.exp (-2) / 2985984 * (2 - β) * kmsNormSq β X ≤ dirichlet β (Lloc β n) X := by sorry

end DaviesMFHeis
