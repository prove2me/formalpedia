-- Prove2me | Theorems.hex_5c.hex_19.Thm_BookProof_HermiteExpWall_l2_gaussPoly_le_of_gint_le
-- name    : BookProof.HermiteExpWall.l2_gaussPoly_le_of_gint_le
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-09T12:11:50.811261+00:00
-- url     : https://prove2.me/theorems/5c19b2d6-62c7-4df8-b505-6c41fb716bd5
-- title:
--   `BookProof.HermiteExpWall.l2_gaussPoly_le_of_gint_le` {q : Polynomial ℝ} {K : ℝ} (hK : 0 ≤ K) (N : ℕ) (h : gint (q * q) ≤ K ^ 2 * gaussMoment (2 * N)) : l2 (gaussPoly q) ≤ K * l2 (
-- statement:
--   Prove the following Lean 4 theorem from `ChapterHermiteExpWall`.
--
--   `BookProof.HermiteExpWall.l2_gaussPoly_le_of_gint_le` {q : Polynomial ℝ} {K : ℝ} (hK : 0 ≤ K) (N : ℕ) (h : gint (q * q) ≤ K ^ 2 * gaussMoment (2 * N)) : l2 (gaussPoly q) ≤ K * l2 (psi N)
--
--   Formalization note: Lean 4 identifier `BookProof.HermiteExpWall.l2_gaussPoly_le_of_gint_le`.

-- Generated from ChapterHermiteExpWall.lean — theorem BookProof.HermiteExpWall.l2_gaussPoly_le_of_gint_le
import Definitions.hex_c5.hex_4e.Def_ChapterStarobinskyPotential
import Mathlib
import Definitions.hex_0c.hex_a3.Def_ChapterHermiteExpWall
import Definitions.hex_c4.hex_8b.Def_ChapterGhostField
import Definitions.hex_bd.hex_75.Def_ChapterHermiteFunctions
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_cc.hex_28.Def_ChapterQgHermiteCore
open BookProof.GhostField
open BookProof.HermiteCore
open BookProof.HermiteProductCore
open BookProof.QgHermiteCore
open BookProof.HermiteExpWall



open MeasureTheory Polynomial
open BookProof.HermiteCore BookProof.Starobinsky BookProof.QgHermiteCore
open BookProof.HermiteProductCore

noncomputable section

theorem BookProof.HermiteExpWall.l2_gaussPoly_le_of_gint_le {q : Polynomial ℝ} {K : ℝ} (hK : 0 ≤ K) (N : ℕ)
    (h : gint (q * q) ≤ K ^ 2 * gaussMoment (2 * N)) :
    l2 (gaussPoly q) ≤ K * l2 (psi N) := by sorry
