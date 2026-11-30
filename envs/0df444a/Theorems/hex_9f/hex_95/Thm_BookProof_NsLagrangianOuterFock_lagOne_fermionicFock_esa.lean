-- Prove2me | Theorems.hex_9f.hex_95.Thm_BookProof_NsLagrangianOuterFock_lagOne_fermionicFock_esa
-- name    : BookProof.NsLagrangianOuterFock.lagOne_fermionicFock_esa
-- status  : Open
-- author  : @leonardopedro
-- created : 2026-11-08T21:29:52.725213+00:00
-- url     : https://prove2.me/theorems/9f9584e8-0d3d-45d2-a38c-1edb3143d2e7
-- title:
--   `BookProof.NsLagrangianOuterFock.lagOne_fermionicFock_esa` (nu : ℝ) (hnu : 0 < nu) (f : Fin 3 → ℝ) : EssentiallySelfAdjointOn (fermionicFockDom lagOneSpace (lpFiniteModes Vel)) (fe
-- statement:
--   Prove the following Lean 4 theorem from `ChapterNsLagrangianOuterFockEsa`.
--
--   `BookProof.NsLagrangianOuterFock.lagOne_fermionicFock_esa` (nu : ℝ) (hnu : 0 < nu) (f : Fin 3 → ℝ) : EssentiallySelfAdjointOn (fermionicFockDom lagOneSpace (lpFiniteModes Vel)) (fermionicFockOp lagOneSpace (lpFiniteModes Vel) (lagOneOp nu hnu f))
--
--   Formalization note: Lean 4 identifier `BookProof.NsLagrangianOuterFock.lagOne_fermionicFock_esa`.

-- Generated from ChapterNsLagrangianOuterFockEsa.lean — theorem BookProof.NsLagrangianOuterFock.lagOne_fermionicFock_esa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_4a.hex_2a.Def_ChapterGraphCoreTransfer
import Definitions.hex_ff.hex_08.Def_ChapterTensorGraphCore
import Definitions.hex_78.hex_31.Def_ChapterFockStatisticsCompletion
import Definitions.hex_be.hex_a3.Def_ChapterPermutationSectorEsa
import Definitions.hex_48.hex_d2.Def_ChapterReducingSubspaceEsa
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_2f.hex_54.Def_ChapterSecondQuantizationCoreEsa
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_59.hex_7b.Def_ChapterYangMillsNonAbelianEsa
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_ed.hex_0b.Def_ChapterNavierStokesLagrangianCanonical
import Definitions.hex_58.hex_3f.Def_ChapterNavierStokesLagrangianKatoRellich
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Mathlib
import Definitions.hex_9a.hex_87.Def_ChapterNsLagrangianOuterFockEsa
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_4a.hex_79.Def_ChapterNavierStokesEsa
import Definitions.hex_43.hex_2b.Def_ChapterNavierStokesThreeComponent
import Definitions.hex_e7.hex_ed.Def_ChapterBddBelowFiberSumEsa
import Definitions.hex_7b.hex_64.Def_ChapterGaussCoreQuadBounds
import Definitions.hex_8c.hex_90.Def_ChapterGroupAverageEsa
import Definitions.hex_ed.hex_0b.Def_ChapterNavierStokesLagrangianCanonical
import Definitions.hex_be.hex_a3.Def_ChapterPermutationSectorEsa
import Definitions.hex_45.hex_72.Def_ChapterScalarDGammaEsa
import Definitions.hex_7c.hex_89.Def_ChapterShiftedQuadraticEsa
import Definitions.hex_d9.hex_28.Def_ChapterFockStatisticsEsa
open BookProof.FockStatistics
open BookProof.NavierStokesFlow.ThreeComponent



open scoped TensorProduct
open BookProof.FarisLavine BookProof.GraphCore BookProof.TensorCore
open BookProof.PermSector BookProof.ReducedEsa
open BookProof.DirectSumEsa BookProof.SecondQuantizationCore
open BookProof.YangMillsHermite BookProof.HermiteProductCore
open BookProof.NavierStokesFlow BookProof.NavierStokesFlow.LagrangianCanonical
open BookProof.NavierStokesFlow.LagrangianKatoRellich
open BookProof.NavierStokesFlow.ThreeComponent BookProof.NavierStokesFlow.IkebeKato

noncomputable section

theorem BookProof.NsLagrangianOuterFock.lagOne_fermionicFock_esa (nu : ℝ) (hnu : 0 < nu) (f : Fin 3 → ℝ) :
    EssentiallySelfAdjointOn (fermionicFockDom lagOneSpace (lpFiniteModes Vel))
      (fermionicFockOp lagOneSpace (lpFiniteModes Vel) (lagOneOp nu hnu f)) := by sorry
