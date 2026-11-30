-- Prove2me | Theorems.hex_85.hex_5e.Thm_GlobalTheory_CompanionTheory_Ar_Rec_slC_tendsto
-- name    : GlobalTheory.CompanionTheory.Ar.Rec.slC_tendsto
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:18:42.187387+00:00
-- url     : https://prove2.me/theorems/855e7b06-fbc0-5d65-aa4f-168cbd766b88
-- title:
--   Rec: sl C tendsto
-- statement:
--   The Rec construction uses the sl C tendsto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/SlCTendsto.lean#L130-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/SlCTendsto.lean#L130-L132

import Mathlib
import Definitions.hex_34.hex_66.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EvLApply
import Definitions.hex_81.hex_ed.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlCTendsto
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Filter Topology
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {Q : Par D} {M : ℕ} (S : SharpGeo Q M) (i : Fin D.R.m)

theorem GlobalTheory.CompanionTheory.Ar.Rec.slC_tendsto {up : RW D} (B : MbarIn S i up) (Z : Cmp S i) :
    Tendsto (fun s => B.top Z s / (((Dn D : ℝ) + 1) * B.dg Z s)) (𝓝[>] 0) (𝓝 (slC S i B Z)) := by sorry
