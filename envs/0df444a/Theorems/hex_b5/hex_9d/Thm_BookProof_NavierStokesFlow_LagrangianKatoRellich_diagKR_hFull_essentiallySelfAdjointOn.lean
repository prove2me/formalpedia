-- Prove2me | Theorems.hex_b5.hex_9d.Thm_BookProof_NavierStokesFlow_LagrangianKatoRellich_diagKR_hFull_essentiallySelfAdjointOn
-- name    : BookProof.NavierStokesFlow.LagrangianKatoRellich.diagKR_hFull_essentiallySelfAdjointOn
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-09-13T00:19:54.116821+00:00
-- url     : https://prove2.me/theorems/b59d3177-6395-445d-b671-e5a927e498d4
-- title:
--   The Lean 4 theorem `diagKR_hFull_essentiallySelfAdjointOn` in the `ChapterNavierStokesLagrangianKatoRellich` chapter of the timepiece formalization
-- statement:
--   The Lean 4 theorem `diagKR_hFull_essentiallySelfAdjointOn` in the `ChapterNavierStokesLagrangianKatoRellich` chapter of the timepiece formalization.
-- source:
--   https://github.com/leonardopedro/timepiece/blob/61595bc/BookProof/ChapterNavierStokesLagrangianKatoRellich.lean

-- Generated from ChapterNavierStokesLagrangianKatoRellich.lean — theorem BookProof.NavierStokesFlow.LagrangianKatoRellich.diagKR_hFull_essentiallySelfAdjointOn
import Mathlib
import Definitions.hex_58.hex_3f.Def_ChapterNavierStokesLagrangianKatoRellich
import Definitions.hex_1b.hex_b6.Def_ChapterSirkBandLedger
import Definitions.hex_2e.hex_80.Def_ChapterRitzCertificate
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.LagrangianKatoRellich
open Filter Topology
open BookProof.NavierStokesFlow.FullEsa BookProof.NavierStokesFlow.LagrangianEsa BookProof.FarisLavine
open BookProof.EsaClosure BookProof.HashimotoShiftInvert BookProof.HermiteGalerkin
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable (L : LagrangianFullData F)


























variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable (L : LagrangianFullData F)








open BookProof.NavierStokesFlow.LpNat BookProof.NavierStokesFlow.DiagonalEsa

theorem BookProof.NavierStokesFlow.LagrangianKatoRellich.diagKR_hFull_essentiallySelfAdjointOn :
    EssentiallySelfAdjointOn diagKR.D (lagrangianCore diagKR) := by sorry
