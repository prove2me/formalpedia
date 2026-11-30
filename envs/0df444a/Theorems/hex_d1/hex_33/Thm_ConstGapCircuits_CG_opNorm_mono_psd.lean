-- Prove2me | Theorems.hex_d1.hex_33.Thm_ConstGapCircuits_CG_opNorm_mono_psd
-- name    : ConstGapCircuits.CG.opNorm_mono_psd
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:24:34.04344+00:00
-- url     : https://prove2.me/theorems/d133a6af-a80f-5cc0-94f2-ac16fc69cf32
-- title:
--   Operator norm is monotone on positive semidefinite matrices
-- statement:
--   If $0\preceq X\preceq Y$ are Hermitian matrices, then $\|X\|\le\|Y\|$ in the Euclidean operator norm.
--
--   This is the step $\|\mathbb E_{\Sigma'}\rho\|\le\|\mathbb E_{\Sigma}\rho\|$, eq. (4.14) of the source, after enlarging subgroups.
-- source:
--   Baer--Haah, Random unitary circuits with constant spectral gap (STOC 2027 submission #15), Theorem 4.1, eq. (4.14)

import Definitions.hex_d7.hex_3f.Def_ConstGapCircuits_walks
open scoped ComplexOrder

namespace ConstGapCircuits

theorem CG.opNorm_mono_psd {d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℂ)
    (hX : X.PosSemidef) (hXY : (Y - X).PosSemidef) : opNorm X ≤ opNorm Y := by sorry

end ConstGapCircuits
