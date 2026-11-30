-- Prove2me | Theorems.hex_90.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_segre_pblk_smul_500f4e0514cf
-- name    : P2M_GroundTheory_Heights__Heights_segre_pblk_smul_500f4e0514cf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T04:55:55.787873+00:00
-- url     : https://prove2.me/theorems/90aa0a99-1cfd-51aa-ab52-b689b19111be
-- title:
--   P2 M Ground Theory Heights  Heights segre pblk smul 500f4e0514cf: P2 M Ground Theory Heights  Heights segre pblk smul 500f4e0514cf
-- statement:
--   The P2 M Ground Theory Heights  Heights segre pblk smul 500f4e0514cf construction uses the P2 M Ground Theory Heights  Heights segre pblk smul 500f4e0514cf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PConeSheetParam.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PConeSheetParam.lean#L31-L34

import Mathlib
import Definitions.hex_4b.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsConeSheetParam
import Definitions.hex_40.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsConeSheetCover
import Definitions.hex_42.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsConeProjHyperplaneNull
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_b7.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeSheetParam
import Theorems.hex_98.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_Geo_mcPts_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Matrix Filter Topology Set
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsArithVar IsGoodProj IsSheet fibre segre mcPts
  IsMultiHomogIdeal mcPts_smul)
variable {n : ℕ}

theorem P2M_GroundTheory_Heights__Heights_segre_pblk_smul_500f4e0514cf (t : ℂ) (z : (Σ k, PBlk n k) → ℂ) :
    segre (fun p => t * z p) = t • segre z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«segre_pblk_smul» := P2M_GroundTheory_Heights__Heights_segre_pblk_smul_500f4e0514cf
