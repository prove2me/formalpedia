-- Prove2me | Theorems.hex_71.hex_44.Thm_BookProof_ChapterSirkPerSystemFlowBound_sirk_scheme_tendsto
-- name    : BookProof.ChapterSirkPerSystemFlowBound.sirk_scheme_tendsto
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-05T21:50:51.540981+00:00
-- url     : https://prove2.me/theorems/7144bed0-ce93-431a-9f1f-80ee13956224
-- title:
--   `BookProof.ChapterSirkPerSystemFlowBound.sirk_scheme_tendsto` {X : E →L[ℂ] E} {S : Set ℂ} {C Dmin h : ℝ} (hh : 0 < h) (hS : numRange X ⊆ S) {Gm : ℕ → Type*} [∀ m, NormedAddCommGrou
-- statement:
--   Prove the following Lean 4 theorem from `ChapterSirkPerSystemFlowBound`.
--
--   `BookProof.ChapterSirkPerSystemFlowBound.sirk_scheme_tendsto` {X : E →L[ℂ] E} {S : Set ℂ} {C Dmin h : ℝ} (hh : 0 < h) (hS : numRange X ⊆ S) {Gm : ℕ → Type*} [∀ m, NormedAddCommGroup (Gm m)] [∀ m, InnerProductSpace ℂ (Gm m)] [∀ m, CompleteSpace (Gm m)] (V : ∀ m, Gm m →L[ℂ] E) (s : ∀ m, RationalScheme E (Gm m)) (hs : ∀ m, IsSirkScheme X (V m) S C Dmin h m (s m)) (flow : E →L[ℂ] E) (hflow : ∀ m, flow = (s m).psiX) (v : E) (hv : ∀ m, V m ((V m).adjoint v) = v) : Tendsto (fun m => ‖flow v - sirkApprox (V m) (s m).psiB v‖) atTop (𝓝 0)
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterSirkPerSystemFlowBound.sirk_scheme_tendsto`.

-- Generated from ChapterSirkPerSystemFlowBound.lean — theorem BookProof.ChapterSirkPerSystemFlowBound.sirk_scheme_tendsto
import Definitions.hex_99.hex_7d.Def_ChapterH4
import Definitions.hex_48.hex_aa.Def_ChapterH6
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
import Definitions.hex_2d.hex_ef.Def_ChapterH9
import Definitions.hex_f5.hex_da.Def_ChapterSirkEndToEnd
open BookProof.ChapterH9
open BookProof.ChapterSirkEndToEnd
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

theorem BookProof.ChapterSirkPerSystemFlowBound.sirk_scheme_tendsto {X : E →L[ℂ] E} {S : Set ℂ} {C Dmin h : ℝ} (hh : 0 < h)
    (hS : numRange X ⊆ S)
    {Gm : ℕ → Type*} [∀ m, NormedAddCommGroup (Gm m)] [∀ m, InnerProductSpace ℂ (Gm m)]
    [∀ m, CompleteSpace (Gm m)]
    (V : ∀ m, Gm m →L[ℂ] E) (s : ∀ m, RationalScheme E (Gm m))
    (hs : ∀ m, IsSirkScheme X (V m) S C Dmin h m (s m))
    (flow : E →L[ℂ] E) (hflow : ∀ m, flow = (s m).psiX) (v : E)
    (hv : ∀ m, V m ((V m).adjoint v) = v) :
    Tendsto (fun m => ‖flow v - sirkApprox (V m) (s m).psiB v‖) atTop (𝓝 0) := by sorry
