-- Prove2me | Theorems.hex_7d.hex_0e.Thm_Formalism_L2_SG_Pf_ProdConvCut2_prodConv_of_vol_locPos
-- name    : Formalism.L2.SG.Pf.ProdConvCut2.prodConv_of_vol_locPos
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:48:16.121207+00:00
-- url     : https://prove2.me/theorems/7d0efd5f-8bb4-5fe6-8b90-eec2433be1da
-- title:
--   Prod Conv Cut2: prod Conv of vol loc Pos
-- statement:
--   The Prod Conv Cut2 construction uses the prod Conv of vol loc Pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ProdConvOfVolLocPos.lean#L32-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ProdConvOfVolLocPos.lean#L32-L49

import Mathlib
import Definitions.hex_60.hex_ac.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ProdConvCut
import Definitions.hex_bf.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ProdConvOfVolLocPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ProdConvCut2
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.TypedSets Formalism.L2.SG.LocVol Formalism.L2.SG.Pf.ProdConvCut
variable {D : D7} (X : HidaSetting D) (u u' : D.what₂.Word) (ψ : AddChar (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF X.B.I.F) ℂ)

theorem Formalism.L2.SG.Pf.ProdConvCut2.prodConv_of_vol_locPos (h1 : VolOneAEC X u u' ψ) (hM : MXAE X u u' ψ) (h2 : LocPosC X u u' ψ) (h3 : AlConvC X u u') :
    ProdConv X u u' ψ := by sorry
