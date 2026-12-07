-- Prove2me | Theorems.hex_7f.hex_97.Thm_PositivityTheory_ThKCT_ctKernel_of
-- name    : PositivityTheory.ThKCT.ctKernel_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:38:06.716883+00:00
-- url     : https://prove2.me/theorems/7f97217d-4b78-52aa-8b23-93c08c3a8a5d
-- title:
--   Th KCT: ct Kernel of
-- statement:
--   The Th KCT construction uses the ct Kernel of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/Kernel.lean#L126-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/Kernel.lean#L126-L177

import Definitions.hex_da.hex_99.Def_Development_WeilBound_ThetaLifts_SmallCones_ConstantTermRationalUnipotentInvariant
import Definitions.hex_8f.hex_67.Def_Development_WeilBound_ThetaLifts_SmallCones_ContinuousEvI
import Definitions.hex_64.hex_3d.Def_Development_WeilBound_ThetaLifts_SmallCones_ThetaKernelGeneralIdentity
import Definitions.hex_f6.hex_ad.Def_Development_WeilBound_ThetaLifts_SmallCones_Kernel
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT
open scoped Matrix
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEst PositivityTheory.ThKG PositivityTheory.ThKG.Tow Ker

theorem PositivityTheory.ThKCT.ctKernel_of (hE : ThetaExp) (hQ : EvUniq) (hS : Slice) (hA : EvAdm) (hW : MixW) (hX : MixX) (hT : ThetaBasic) (hP : PairEx)
    (hL : Low) (hU : UnipEx) (hG : GrpTop) (hO : EpsOf) : CTKernel := by sorry
