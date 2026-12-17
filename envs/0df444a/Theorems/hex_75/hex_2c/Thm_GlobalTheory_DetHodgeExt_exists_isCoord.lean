-- Prove2me | Theorems.hex_75.hex_2c.Thm_GlobalTheory_DetHodgeExt_exists_isCoord
-- name    : GlobalTheory.DetHodgeExt.exists_isCoord
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:00:59.349277+00:00
-- url     : https://prove2.me/theorems/752c2920-9db2-553d-ba2e-0a700bd735d1
-- title:
--   Det Hodge Ext: exists is Coord
-- statement:
--   The Det Hodge Ext construction uses the exists is Coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothExtensionOfPhaseFunction.lean#L118-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothExtensionOfPhaseFunction.lean#L118-L122

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_b4.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialSmoothOffBoundary
import Definitions.hex_22.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsLnRatioMetLe
import Definitions.hex_8b.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPreconnectedComplexPointsOpenVariety
import Definitions.hex_b3.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlatSectionEqHorizontalGenerator
import Definitions.hex_21.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MetricConjugationSymmetry
import Definitions.hex_18.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FamilyMetricsSmooth
import Definitions.hex_ca.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotIsBettiZero
import Definitions.hex_0d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothExtensionOfPhaseFunction
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_15.hex_de.Thm_GlobalTheory_PtTie_PtTieF_base
import Theorems.hex_56.hex_45.Thm_GlobalTheory_PtTie_SecTieF_base
import Theorems.hex_fb.hex_a7.Thm_GlobalTheory_ShFam_CoordUniq_exists_isCoord
import Theorems.hex_12.hex_08.Thm_GlobalTheory_TrueGeo_ExtConj_pts
import Theorems.hex_1a.hex_f9.Thm_GlobalTheory_ZJ_TestNorm_IsLift_base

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
open AlgebraicGeometry CategoryTheory Limits NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.GradedNorm GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open GlobalTheory.ShFam.Hor GlobalTheory.Mean4O
open scoped ComplexOrder Classical
open GlobalTheory GlobalTheory.DetHodgeExt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
variable {Z : Model Xo c β} {F : Type} [Field F] [NumberField F] {e : F ≃+* c.F} (Y : FlagCpt Z e) {σ : F →+* ℂ}

theorem GlobalTheory.DetHodgeExt.exists_isCoord (n : Letter Dw → ℤ) {s : Y.Y.Fn} (p : Y.Y.pts σ) (hs : (divOf Y n).GeneratesAt (Var.base p) s) :
    ∃ (g : Y.FrameAt p) (v : ℂ), IsCoord Y p.1 g n s v := by sorry
