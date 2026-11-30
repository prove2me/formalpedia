-- Prove2me | Theorems.hex_4d.hex_52.Thm_GlobalTheory_LowestVectorDegree_isFdeg_fdegOf_lowest
-- name    : GlobalTheory.LowestVectorDegree.isFdeg_fdegOf_lowest
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:55:33.553473+00:00
-- url     : https://prove2.me/theorems/4d529c21-0b42-56c6-914f-d96a966e17cc
-- title:
--   Lowest Vector Degree: is Fdeg fdeg Of lowest
-- statement:
--   The Lowest Vector Degree construction uses the is Fdeg fdeg Of lowest property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsFdegFdegOfLowest.lean#L8-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsFdegFdegOfLowest.lean#L8-L11

import Mathlib
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_e6.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsFdegFdegOfOfIsDS
import Definitions.hex_94.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsFdegFdegOfLowest
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open GlobalTheory GlobalTheory.LowestVectorDegree

theorem GlobalTheory.LowestVectorDegree.isFdeg_fdegOf_lowest : ∀ (D : D7) (X : HidaSetting D) (v : InfinitePlace X.B.I.F),
    IsFdeg (Formalism.REAL.muG (X.B.I.ε v)) (X.B.σ v)
      (fdegOf (Formalism.REAL.muG (X.B.I.ε v)) (X.B.σ v) (X.B.w v)) := by sorry
