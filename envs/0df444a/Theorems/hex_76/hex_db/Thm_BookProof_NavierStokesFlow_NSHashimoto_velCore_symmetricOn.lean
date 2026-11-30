-- Prove2me | Theorems.hex_76.hex_db.Thm_BookProof_NavierStokesFlow_NSHashimoto_velCore_symmetricOn
-- name    : BookProof.NavierStokesFlow.NSHashimoto.velCore_symmetricOn
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-09T04:58:41.453997+00:00
-- url     : https://prove2.me/theorems/76db59a4-d066-4a3f-9164-a3d29d0f3306
-- title:
--   The Lean 4 theorem `velCore_symmetricOn` in the `ChapterNavierStokesHashimoto` chapter of the timepiece formalization
-- statement:
--   Formal statement of `BookProof.NavierStokesFlow.NSHashimoto.velCore_symmetricOn` from the timepiece Lean 4 formalization.
-- source:
--   https://github.com/leonardopedro/timepiece

-- Generated from ChapterNavierStokesHashimoto.lean — theorem BookProof.NavierStokesFlow.NSHashimoto.velCore_symmetricOn
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_ac.hex_ad.Def_ChapterComplexShiftCore
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_f5.hex_26.Def_ChapterHermiteGalerkinFriedrichs
import Mathlib
import Definitions.hex_e3.hex_f6.Def_ChapterNavierStokesHashimoto
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_4a.hex_79.Def_ChapterNavierStokesEsa
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Definitions.hex_43.hex_2b.Def_ChapterNavierStokesThreeComponent
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
open BookProof.NavierStokesFlow.IkebeKato
open BookProof.NavierStokesFlow.ThreeComponent
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.NSHashimoto


open Filter Topology



open BookProof.FarisLavine BookProof.HashimotoShiftInvert BookProof.EsaClosure
open BookProof.HermiteGalerkin
open BookProof.NavierStokesFlow.ThreeComponent
open BookProof.NavierStokesFlow.IkebeKato

variable (A : Matrix (Fin 3) (Fin 3) ℝ) (c : Fin 3 → ℝ)

theorem BookProof.NavierStokesFlow.NSHashimoto.velCore_symmetricOn : SymmetricOn (lpFiniteModes Vel) (velCore A c) := by sorry
