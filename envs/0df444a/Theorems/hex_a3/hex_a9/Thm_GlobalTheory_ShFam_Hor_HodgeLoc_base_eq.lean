-- Prove2me | Theorems.hex_a3.hex_a9.Thm_GlobalTheory_ShFam_Hor_HodgeLoc_base_eq
-- name    : GlobalTheory.ShFam.Hor.HodgeLoc.base_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:06:31.140287+00:00
-- url     : https://prove2.me/theorems/a3a960fb-f50e-53a5-8ce1-f6c27e7425c6
-- title:
--   Hodge Loc: base eq
-- statement:
--   The Hodge Loc construction uses the base eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LogChartLinearIndependent.lean#L19-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LogChartLinearIndependent.lean#L19-L31

import Mathlib
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_1f.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExponentialChartAtPointStatement
import Definitions.hex_9d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConstantPeriodMarkingUniversalCover
import Definitions.hex_e5.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RiemannFormFramePoint
import Definitions.hex_75.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFrPtPtFOfEigFrame
import Definitions.hex_87.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LogChartLinearIndependent
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_30.hex_b6.Thm_GlobalTheory_FamSpan_base_eq
import Theorems.hex_7f.hex_48.Thm_GlobalTheory_GroupGlue_base_eq
import Theorems.hex_bf.hex_16.Thm_GlobalTheory_PhiPull_base_eq
import Theorems.hex_e9.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_PullbackComparison_base_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.GradedNorm GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor
open scoped Topology ComplexOrder
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.HodgeLoc
open GlobalTheory.ArcQ

theorem GlobalTheory.ShFam.Hor.HodgeLoc.base_eq {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {Z : Model Xo c (algebraMap (𝓞 c.F) c.F)} {R : Type} [CommRing R]
  {w w' : Sp R ⟶ Z.oF.t.G.left} (h : w ≫ Z.m.φ = w' ≫ Z.m.φ) : w = w' := by sorry
