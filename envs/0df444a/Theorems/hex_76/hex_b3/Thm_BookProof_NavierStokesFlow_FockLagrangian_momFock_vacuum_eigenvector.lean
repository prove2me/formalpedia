-- Prove2me | Theorems.hex_76.hex_b3.Thm_BookProof_NavierStokesFlow_FockLagrangian_momFock_vacuum_eigenvector
-- name    : BookProof.NavierStokesFlow.FockLagrangian.momFock_vacuum_eigenvector
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-18T21:45:33.313509+00:00
-- url     : https://prove2.me/theorems/76b3e1b5-9524-4001-93f5-a34f13b3f188
-- title:
--   `BookProof.NavierStokesFlow.FockLagrangian.momFock_vacuum_eigenvector` : ((momFock.data.hFull ⟨vacState, vacState_mem_core⟩ : momFock.core) : Lp ℂ 2 fockR) = 0
-- statement:
--   Prove the following Lean 4 theorem from `ChapterNavierStokesFockParcels`.
--
--   `BookProof.NavierStokesFlow.FockLagrangian.momFock_vacuum_eigenvector` : ((momFock.data.hFull ⟨vacState, vacState_mem_core⟩ : momFock.core) : Lp ℂ 2 fockR) = 0
--
--   Formalization note: Lean 4 identifier `BookProof.NavierStokesFlow.FockLagrangian.momFock_vacuum_eigenvector`.

-- Generated from ChapterNavierStokesFockParcels.lean — theorem BookProof.NavierStokesFlow.FockLagrangian.momFock_vacuum_eigenvector
import Mathlib
import Definitions.hex_b5.hex_ba.Def_ChapterNavierStokesFockParcels
import Definitions.hex_dd.hex_bd.Def_ChapterNavierStokesFlow
import Definitions.hex_89.hex_2a.Def_ChapterNavierStokesFockContinuum
import Definitions.hex_43.hex_2b.Def_ChapterNavierStokesThreeComponent
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_dd.hex_a3.Def_ChapterNavierStokesFockLagrangian
import Theorems.hex_41.hex_cb.Thm_BookProof_NavierStokesFlow_FockLagrangian_vacState_mem_core
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.ThreeComponent
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.FockLagrangian


open MeasureTheory



open FullEsa FockContinuum

variable {Ω : Type*} [MeasurableSpace Ω]

theorem BookProof.NavierStokesFlow.FockLagrangian.momFock_vacuum_eigenvector :
    ((momFock.data.hFull ⟨vacState, vacState_mem_core⟩ : momFock.core) : Lp ℂ 2 fockR) = 0 := by sorry
