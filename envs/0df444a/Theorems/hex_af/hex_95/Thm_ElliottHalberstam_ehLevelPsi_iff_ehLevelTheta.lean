-- Prove2me | Theorems.hex_af.hex_95.Thm_ElliottHalberstam_ehLevelPsi_iff_ehLevelTheta
-- name    : ElliottHalberstam.ehLevelPsi_iff_ehLevelTheta
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:32:12.570475+00:00
-- url     : https://prove2.me/theorems/af95ce6f-1942-5309-b61b-227207052d55
-- title:
--   The ψ and ϑ forms of EH(θ) are equivalent for θ < 1
-- statement:
--   For every $\theta < 1$, the level-$\theta$ Elliott–Halberstam bound in the $\psi$ form,
--   $$\sum_{1 \le q \le x^\theta} E_\psi(x;q) \ll_A \frac{x}{(\log x)^A},$$
--   holds if and only if the same bound holds with $E_\vartheta(x;q) = \max_{(a,q)=1}|\vartheta(x;q,a) - \vartheta(x)/\varphi(q)|$ in place of $E_\psi$.
--
--   _Role:_ the first step from the $\psi$ form to the $\pi$ form of Bombieri–Vinogradov.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/ThetaForm.lean#L435-L459

import Mathlib
import Definitions.hex_c3.hex_af.Def_EH_ThetaForm

open Finset Real ArithmeticFunction
open ElliottHalberstam

theorem ElliottHalberstam.ehLevelPsi_iff_ehLevelTheta {θ : ℝ} (hθ : θ < 1) : EHLevelPsi θ ↔ EHLevelTheta θ := by sorry
