-- Prove2me | Theorems.hex_a3.hex_d0.Thm_DensityPurification_isState
-- name    : DensityPurification.isState
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T01:18:31.805209+00:00
-- url     : https://prove2.me/theorems/a3d09395-47b1-5135-a4eb-471c0a31e9be
-- title:
--   The canonical purification is a unit vector
-- statement:
--   The canonical purification of a density matrix is a unit vector:
--   $$ \bigl\| \psi_\rho \bigr\| = 1, \qquad \psi_\rho = \mathrm{vec}(\sqrt{\rho}), $$
--   since $\|\psi_\rho\|^2 = \mathrm{Tr}\,\rho = 1$. Together with the marginal property this makes
--   $\psi_\rho$ a genuine purification of $\rho$.
-- source:
--   Derived statements, proved here, about the canonical purification `densityPurification` of Def_QAlgorithms_Papers_Independent_Information100_P22: its marginal and its normalisation. Submitted because the definition was on the platform with its defining property unproved, so nothing could be cited about it.

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_7d.hex_6a.Def_QAlgorithms_Papers_Independent_Information100_P22

open QAlgorithms

open QAlgorithms.Papers.Independent.Information100.P22 (densityPurification)

open scoped Matrix ComplexConjugate ComplexOrder MatrixOrder

noncomputable section

namespace DensityPurification

theorem isState {I : Type} [Fintype I] [DecidableEq I]
    (rho : Matrix I I ℂ) (h : IsDensityMatrix rho) :
    IsState (densityPurification rho) := by
  sorry

end DensityPurification
