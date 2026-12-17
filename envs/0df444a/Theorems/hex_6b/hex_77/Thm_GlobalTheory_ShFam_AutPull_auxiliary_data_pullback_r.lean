-- Prove2me | Theorems.hex_6b.hex_77.Thm_GlobalTheory_ShFam_AutPull_auxiliary_data_pullback_r
-- name    : GlobalTheory.ShFam.AutPull.auxiliary_data_pullback_r
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:20:10.889611+00:00
-- url     : https://prove2.me/theorems/6b77a9e2-a55e-5030-87c7-ec95c0d162fb
-- title:
--   Aut Pull: auxiliary data pullback r
-- statement:
--   The Aut Pull construction uses the auxiliary data pullback r property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPullbackRadiusData.lean#L236-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPullbackRadiusData.lean#L236-L237

import Mathlib
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
import Definitions.hex_18.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncToroidalGenericBoundaryOfSncBoundary
import Definitions.hex_7f.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClosedNullSetCharts
import Definitions.hex_c7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPullbackRadiusData
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt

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
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ShFam GlobalTheory.ShFam.GalCarry
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.AutPull
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
  {Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β} [SmoothOfRelativeDimension Dw.dim (genStr Z)]

theorem GlobalTheory.ShFam.AutPull.auxiliary_data_pullback_r (T : Tw Z) (x : OddPrimesWithRootsOfUnity Z) (σ : c.F →+* ℂ) (y : CxPts (genStr Z) σ) :
    (auxiliary_data_pullback T x).r σ y = x.r σ (T.pt y) := by sorry
