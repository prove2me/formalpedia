-- Prove2me | Theorems.hex_91.hex_7f.Thm_Formalism_L2_SG_Pf_LsNc5_spanLt_eq
-- name    : Formalism.L2.SG.Pf.LsNc5.spanLt_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T18:17:22.192947+00:00
-- url     : https://prove2.me/theorems/917fb9b2-d58b-59a6-aabf-10ffb084003b
-- title:
--   Ls Nc5: span Lt eq
-- statement:
--   The Ls Nc5 construction uses the span Lt eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/KapEqParts.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/KapEqParts.lean#L15-L16

import Mathlib
import Definitions.hex_dc.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_FrameZZEqNegT
import Definitions.hex_0e.hex_17.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_KapEqParts
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span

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

theorem Formalism.L2.SG.Pf.LsNc5.spanLt_eq {n r : ℕ} (e : Fin r → Fin n → ℂ) (a : ℕ) :
    spanLt e a = Submodule.span ℂ (e '' {b | b.1 < a}) := by sorry
