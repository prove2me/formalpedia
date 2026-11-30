-- Prove2me | Theorems.hex_6c.hex_80.Thm_GlobalTheory_CompanionTheory_Ar_FlagPull_gr_gen_pull
-- name    : GlobalTheory.CompanionTheory.Ar.FlagPull.gr_gen_pull
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:19:56.85927+00:00
-- url     : https://prove2.me/theorems/6c807b39-f16c-571d-8050-bbb69f940ed8
-- title:
--   Flag Pull: gr gen pull
-- statement:
--   The Flag Pull construction uses the gr gen pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/StalkSpecializesBijective.lean#L82-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/StalkSpecializesBijective.lean#L82-L106

import Mathlib
import Definitions.hex_2f.hex_db.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TwTan
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_3a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrIsGenAt
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_78.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkSpecializesBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagPull
variable {X X' : Scheme.{0}} {Ω Ω' E F : Type} [Field Ω] [Field Ω'] [AddCommGroup E] [Module Ω E] [AddCommGroup F]
  [Module Ω' F] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {ξ' : Spec (CommRingCat.of Ω') ⟶ X'} {f : X' ⟶ X} {i : Ω →+* Ω'}
  {j : E →+ F}

theorem GlobalTheory.CompanionTheory.Ar.FlagPull.gr_gen_pull (hd : Dominates ξ' ξ f i) (hj : IsExtOver i j) {L : Lat ξ E} {r : ℕ} {b₀ : Fin r → E}
    (hb₀ : LinearIndependent Ω b₀) (hL : L.IsFlagVBOn Set.univ b₀) (p' : Cpt ξ') (hp : genPt ξ ⤳ f p'.1) (k : Fin r) :
    ∃ t : Ω, (L.gr b₀ k).IsGenAt ⟨f p'.1, hp⟩ t ∧ ((L.pull ξ' f j).gr (fun k => j (b₀ k)) k).IsGenAt p' (i t) := by sorry
