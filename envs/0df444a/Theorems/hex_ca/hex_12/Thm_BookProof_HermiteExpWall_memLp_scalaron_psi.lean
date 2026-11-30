-- Prove2me | Theorems.hex_ca.hex_12.Thm_BookProof_HermiteExpWall_memLp_scalaron_psi
-- name    : BookProof.HermiteExpWall.memLp_scalaron_psi
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-09T12:10:47.032967+00:00
-- url     : https://prove2.me/theorems/ca1231f8-2b39-4c7b-a50f-476880f8b74d
-- title:
--   `BookProof.HermiteExpWall.memLp_scalaron_psi` (M alpha : ℝ) (hM : 0 < M) (N : ℕ) : MemLp (fun x => starobinskyV M alpha x * psi N x) 2 volume
-- statement:
--   Prove the following Lean 4 theorem from `ChapterHermiteExpWall`.
--
--   `BookProof.HermiteExpWall.memLp_scalaron_psi` (M alpha : ℝ) (hM : 0 < M) (N : ℕ) : MemLp (fun x => starobinskyV M alpha x * psi N x) 2 volume
--
--   Formalization note: Lean 4 identifier `BookProof.HermiteExpWall.memLp_scalaron_psi`.

-- Generated from ChapterHermiteExpWall.lean — theorem BookProof.HermiteExpWall.memLp_scalaron_psi
import Definitions.hex_bd.hex_75.Def_ChapterHermiteFunctions
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Mathlib
import Definitions.hex_0c.hex_a3.Def_ChapterHermiteExpWall
import Definitions.hex_c4.hex_8b.Def_ChapterGhostField
import Definitions.hex_cc.hex_28.Def_ChapterQgHermiteCore
import Definitions.hex_9d.hex_97.Def_ChapterSirkFinitePrecision
import Definitions.hex_c5.hex_4e.Def_ChapterStarobinskyPotential
open BookProof.GhostField
open BookProof.QgHermiteCore
open BookProof.SirkFinitePrecision
open BookProof.SirkFinitePrecision.CertInterval
open BookProof.Starobinsky
open BookProof.HermiteExpWall



open MeasureTheory Polynomial
open BookProof.HermiteCore BookProof.Starobinsky BookProof.QgHermiteCore
open BookProof.HermiteProductCore

noncomputable section

theorem BookProof.HermiteExpWall.memLp_scalaron_psi (M alpha : ℝ) (hM : 0 < M) (N : ℕ) :
    MemLp (fun x => starobinskyV M alpha x * psi N x) 2 volume := by sorry
