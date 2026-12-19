-- Prove2me | Theorems.hex_a4.hex_3f.Thm_GlobalTheory_ShareOn_shareW_of_modelAt
-- name    : GlobalTheory.ShareOn.shareW_of_modelAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T10:22:33.025359+00:00
-- url     : https://prove2.me/theorems/a43fb80c-0e15-50ac-b5e5-5992cefb4cd2
-- title:
--   Share On: share W of model At
-- statement:
--   The Share On construction uses the share W of model At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankEqOfSemilinear.lean#L118-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankEqOfSemilinear.lean#L118-L157

import Mathlib
import Definitions.hex_c3.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsArchOne
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_GreenSeriesSt
import Definitions.hex_f8.hex_e3.Def_Formalism_LocalToGlobal_GlobalTheory_IrreducibleOfCountSizes
import Definitions.hex_c5.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoLevelFlagDomainCuspFormRanksShiftedWeightsStatement
import Definitions.hex_bb.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoLevelFlagDomainEigenspaceShareStatement
import Definitions.hex_99.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteCuspFormsFiniteRegularRepresentationStatement
import Definitions.hex_71.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWhittakerCharacterPairStatement
import Definitions.hex_66.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShareSizeBoundsAlongFamilyStatement
import Definitions.hex_e8.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankIInfKerEqOfIsBaseChangeFamilyStatement
import Definitions.hex_53.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankEqOfSemilinear
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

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
open Module
open GlobalTheory GlobalTheory.ShareOn
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.CovTop
open GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {Kc : Formalism.MainNotions.G.Consts}
  {Y : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y cX} {Csz : ℝ}

theorem GlobalTheory.ShareOn.shareW_of_modelAt (p : PtAt ex Csz) (i : Fin D.R.m) (T : ℕ) (y : ℝ) (hy : 0 ≤ y) (hM : ModelAt p i T)
    (hH : HalfUnip p p.P.P0)
    (hs : ∀ p0 : ℕ, p0 ≤ D.R.r → 2 * D.R.r + 50 * D.R.r ^ 2 * (D.R.f * (p0 * (D.R.r - p0))) + 2 ≤ T)
    (he : (((D.R.f * (D.R.r * (D.R.r - 1) / 2) : ℕ) : ℝ) * (((D.R.f * (D.R.r * (D.R.r - 1) / 2) : ℕ) : ℝ) + 6) / T ≤ y)) :
    ShareW p i y := by sorry
