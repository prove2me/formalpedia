-- Prove2me | Theorems.hex_c4.hex_7e.Thm_Formalism_L2_SG_Pf_LsNc5_fr_ff
-- name    : Formalism.L2.SG.Pf.LsNc5.fr_ff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T17:47:34.753518+00:00
-- url     : https://prove2.me/theorems/c47ec1e9-cb9b-5f35-8db3-f6bd272d9248
-- title:
--   Ls Nc5: fr ff
-- statement:
--   The Ls Nc5 construction uses the fr ff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/FrameZZEqNegT.lean#L156-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/FrameZZEqNegT.lean#L156-L159

import Mathlib
import Definitions.hex_fa.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MMatEntryMeasurable
import Definitions.hex_05.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipBasis
import Definitions.hex_dc.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_FrameZZEqNegT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LsNc5
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word) (v : InfinitePlace X.B.I.F)

theorem Formalism.L2.SG.Pf.LsNc5.fr_ff (a b : Fin D.R.rS) : hJ (X.B.I.ε v) (fV X v a) (fV X v b) = 0 := by sorry
