-- Prove2me | Theorems.hex_9f.hex_33.Thm_GlobalTheory_ShFam_OddPrimesWithRootsOfUnity_smoothOn_eigMet
-- name    : GlobalTheory.ShFam.OddPrimesWithRootsOfUnity.smoothOn_eigMet
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:39:50.288611+00:00
-- url     : https://prove2.me/theorems/9f33e728-922e-51ca-ab35-56f1afa9b8d7
-- title:
--   Odd Primes With Roots Of Unity: smooth On eig Met
-- statement:
--   The Odd Primes With Roots Of Unity construction uses the smooth On eig Met property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsIsHodgeFrameIff.lean#L66-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsIsHodgeFrameIff.lean#L66-L68

import Mathlib
import Definitions.hex_c5.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalCompactificationData
import Definitions.hex_53.hex_40.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MSmoothOfWeightIffIsCInf
import Definitions.hex_2d.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HodgeGramEqRiemann
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TopologicalSpace Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.GradedNorm
open GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ProjVar.Var GlobalTheory.ShFam.Pad
open scoped ComplexOrder
open GlobalTheory GlobalTheory.ShFam
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.ArcQ GlobalTheory.TrueGeo GlobalTheory.TrueCx
open scoped ContDiff
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Z : Model Xo c β}
variable [SmoothOfRelativeDimension Dw.dim (genStr Z)] (x : OddPrimesWithRootsOfUnity Z) (σ : c.F →+* ℂ)

theorem GlobalTheory.ShFam.OddPrimesWithRootsOfUnity.smoothOn_eigMet : (x.eigMet σ).SmoothOn (manifold Z σ) Set.univ := by sorry
