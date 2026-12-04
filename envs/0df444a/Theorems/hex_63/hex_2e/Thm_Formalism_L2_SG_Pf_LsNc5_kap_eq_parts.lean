-- Prove2me | Theorems.hex_63.hex_2e.Thm_Formalism_L2_SG_Pf_LsNc5_kap_eq_parts
-- name    : Formalism.L2.SG.Pf.LsNc5.kap_eq_parts
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:34:06.819323+00:00
-- url     : https://prove2.me/theorems/632e23eb-70a6-501c-a24a-4956fd0a3539
-- title:
--   Ls Nc5: kap eq parts
-- statement:
--   The Ls Nc5 construction uses the kap eq parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/KapEqParts.lean#L80-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/KapEqParts.lean#L80-L94

import Mathlib
import Definitions.hex_dc.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_FrameZZEqNegT
import Definitions.hex_0e.hex_17.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_KapEqParts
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

theorem Formalism.L2.SG.Pf.LsNc5.kap_eq_parts {s s' : X.B.I.Ginf} (hk : kap X u s = kap X u s') :
    (∀ b a : Fin D.R.rS, b < a → xMat X v s b a = xMat X v s' b a) ∧
    (∀ b, yVec X u v s b = yVec X u v s' b) ∧
    (∀ b j, phiMat X u v s b j = phiMat X u v s' b j) ∧
    (∀ b a : Fin D.R.rS, b < a → (mMat X v s b a - star (mMat X v s a b)) / 2 =
      (mMat X v s' b a - star (mMat X v s' a b)) / 2) ∧
    ∀ a, (mMat X v s a a).im = (mMat X v s' a a).im := by sorry
