-- Prove2me | Theorems.hex_97.hex_95.Thm_BookProof_ChapterSirkPerSystemFlowBound_norm_adjoint_apply_le_of_isometry
-- name    : BookProof.ChapterSirkPerSystemFlowBound.norm_adjoint_apply_le_of_isometry
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-05T21:48:57.440977+00:00
-- url     : https://prove2.me/theorems/9795409f-0560-4718-aab6-b218b5b59295
-- title:
--   `BookProof.ChapterSirkPerSystemFlowBound.norm_adjoint_apply_le_of_isometry` (V : G →L[ℂ] E) (hV : ∀ x : G, ‖V x‖ = ‖x‖) (v : E) : ‖V.adjoint v‖ ≤ ‖v‖
-- statement:
--   Prove the following Lean 4 theorem from `ChapterSirkPerSystemFlowBound`.
--
--   `BookProof.ChapterSirkPerSystemFlowBound.norm_adjoint_apply_le_of_isometry` (V : G →L[ℂ] E) (hV : ∀ x : G, ‖V x‖ = ‖x‖) (v : E) : ‖V.adjoint v‖ ≤ ‖v‖
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterSirkPerSystemFlowBound.norm_adjoint_apply_le_of_isometry`.

-- Generated from ChapterSirkPerSystemFlowBound.lean — theorem BookProof.ChapterSirkPerSystemFlowBound.norm_adjoint_apply_le_of_isometry
import Definitions.hex_99.hex_7d.Def_ChapterH4
import Definitions.hex_48.hex_aa.Def_ChapterH6
import Definitions.hex_2d.hex_ef.Def_ChapterH9
import Definitions.hex_f5.hex_da.Def_ChapterSirkEndToEnd
import Definitions.hex_05.hex_ca.Def_ChapterSirkSpectralGeometry
import Definitions.hex_ba.hex_b2.Def_ChapterSirkPerSystem
import Definitions.hex_ac.hex_ad.Def_ChapterComplexShiftCore
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_c5.hex_4e.Def_ChapterStarobinskyPotential
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_a2.hex_2b.Def_ChapterNavierStokesDeficiency
import Definitions.hex_43.hex_2b.Def_ChapterNavierStokesThreeComponent
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Definitions.hex_e3.hex_f6.Def_ChapterNavierStokesHashimoto
import Definitions.hex_4f.hex_ee.Def_ChapterNavierStokesDiffHashimoto
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Definitions.hex_0b.hex_ab.Def_ChapterNavierStokesLagrangianEsa
import Definitions.hex_58.hex_3f.Def_ChapterNavierStokesLagrangianKatoRellich
import Mathlib
import Definitions.hex_9c.hex_3d.Def_ChapterSirkPerSystemFlowBound
open BookProof.ChapterSirkPerSystemFlowBound

variable {E G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]


noncomputable section

open Filter Topology


open BookProof.ChapterH4 BookProof.ChapterH6 BookProof.ChapterH9
open BookProof.ChapterSirkEndToEnd BookProof.ChapterSirkSpectralGeometry
open BookProof.ChapterSirkPerSystem
open BookProof.HashimotoShiftInvert BookProof.FarisLavine BookProof.EsaClosure
open BookProof.YangMillsFriedrichs BookProof.YangMillsHermite BookProof.HermiteProductCore
open BookProof.Starobinsky
open BookProof.NavierStokesFlow BookProof.NavierStokesFlow.LpNat
open BookProof.NavierStokesFlow.ThreeComponent
open BookProof.NavierStokesFlow.IkebeKato BookProof.NavierStokesFlow.NSHashimoto
open BookProof.NavierStokesFlow.DiffHashimoto BookProof.NavierStokesFlow.DifferentialL2
open BookProof.NavierStokesFlow.LagrangianEsa BookProof.NavierStokesFlow.LagrangianKatoRellich

theorem BookProof.ChapterSirkPerSystemFlowBound.norm_adjoint_apply_le_of_isometry (V : G →L[ℂ] E) (hV : ∀ x : G, ‖V x‖ = ‖x‖)
    (v : E) : ‖V.adjoint v‖ ≤ ‖v‖ := by sorry
