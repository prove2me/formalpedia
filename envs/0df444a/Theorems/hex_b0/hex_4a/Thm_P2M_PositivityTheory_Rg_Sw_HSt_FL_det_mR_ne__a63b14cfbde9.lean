-- Prove2me | Theorems.hex_b0.hex_4a.Thm_P2M_PositivityTheory_Rg_Sw_HSt_FL_det_mR_ne__a63b14cfbde9
-- name    : P2M_PositivityTheory_Rg_Sw_HSt_FL_det_mR_ne__a63b14cfbde9
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:34:12.644605+00:00
-- url     : https://prove2.me/theorems/b04a81aa-2111-5576-ba18-defdee852cb2
-- title:
--   P2 M Positivity Theory Rg Sw HSt FL det m R ne  a63b14cfbde9: P2 M Positivity Theory Rg Sw HSt FL det m R ne  a63b14cfbde9
-- statement:
--   The P2 M Positivity Theory Rg Sw HSt FL det m R ne  a63b14cfbde9 construction uses the P2 M Positivity Theory Rg Sw HSt FL det m R ne  a63b14cfbde9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/CurveHasDerivAt.lean#L47-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/CurveHasDerivAt.lean#L47-L49

import Definitions.hex_21.hex_52.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_FarLoc
import Definitions.hex_1d.hex_c8.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_CurveHasDerivAt
import Theorems.hex_27.hex_83.Thm_PositivityTheory_Rg_Sw_LVs_II_cE_add
import Theorems.hex_3d.hex_6a.Thm_PositivityTheory_Rg_Sw_LVs_II_cE_continuous
import Theorems.hex_05.hex_c9.Thm_PositivityTheory_Rg_Sw_LVs_II_cE_hasDerivAt0
import Theorems.hex_80.hex_6a.Thm_PositivityTheory_Rg_Sw_LVs_II_cE_zero
import Theorems.hex_05.hex_71.Thm_PositivityTheory_Rg_Sw_LVs_II_mulL_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set Filter Topology
open scoped ContDiff
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.FL
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.HSt
open PositivityTheory.Rg.Sw.LVs.II (cE cE_hasDerivAt0 cE_add cE_zero cE_continuous mulL mulL_apply)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}

theorem P2M_PositivityTheory_Rg_Sw_HSt_FL_det_mR_ne__a63b14cfbde9 (g : GR n) : (mR g).det ≠ 0 := by sorry

alias «PositivityTheory».«Rg».«Sw».«HSt».«FL».«det_mR_ne'» := P2M_PositivityTheory_Rg_Sw_HSt_FL_det_mR_ne__a63b14cfbde9
