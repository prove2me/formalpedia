-- Prove2me | Theorems.hex_77.hex_58.Thm_UnifiedStrongConverse_lemma_4
-- name    : UnifiedStrongConverse.lemma_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:31:12.454684+00:00
-- url     : https://prove2.me/theorems/7758b027-4ace-5f8d-9b28-32977a09c081
-- title:
--   Lemma 4 — the hockey-stick quantity $\mathrm{Tr}(\rho-\gamma\sigma)^+$ is monotone under CPTP maps
-- statement:
--   For positive semidefinite $\rho,\sigma$, a scalar $\gamma>0$ and every CPTP map $E$: $\mathrm{Tr}(\rho-\gamma\sigma)^+\ge\mathrm{Tr}[E(\rho)-\gamma E(\sigma)]^+$ (A1), where $X^+$ is the positive part of the Hermitian $X$.
--
--   Differences from the source: none.
-- source:
--   N. Sharma and N. A. Warsi, On the strong converses for the quantum channel capacity theorems, arXiv:1205.1712v3, Lemma 4, p. 18, Eq. (A1)

import Mathlib
import Definitions.hex_47.hex_49.Def_RegChannelRenyi_Quantum
import Definitions.hex_ef.hex_79.Def_UnifiedStrongConverse_Basic
import Definitions.hex_93.hex_cf.Def_UnifiedStrongConverse_GenDiv
import Definitions.hex_23.hex_a8.Def_UnifiedStrongConverse_Codes

set_option autoImplicit false

open Matrix MatrixMap RegChannelRenyi Filter
open scoped ComplexOrder Kronecker Topology

namespace UnifiedStrongConverse

/-- **Lemma 4** (arXiv:1205.1712v3, Lemma 4, p. 18, Eq. (A1)). For `ρ, σ ≥ 0`, `γ > 0` and every
CPTP map `E`: `Tr(ρ − γσ)⁺ ≥ Tr[E(ρ) − γE(σ)]⁺`. -/
theorem lemma_4 {d d' : Type} [Fintype d] [DecidableEq d] [Fintype d'] [DecidableEq d']
    (ρ σ : Matrix d d ℂ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (γ : ℝ) (hγ : 0 < γ)
    (E : MatrixMap d d' ℂ) (hE : IsCPTP E) :
    hockeyStick γ (E ρ) (E σ) ≤ hockeyStick γ ρ σ := by sorry

end UnifiedStrongConverse
