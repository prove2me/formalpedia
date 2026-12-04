-- Prove2me | Theorems.hex_71.hex_36.Thm_Formalism_IndefR_ModelConjugation_match_X
-- name    : Formalism.IndefR.ModelConjugation.match_X
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:16:27.779198+00:00
-- url     : https://prove2.me/theorems/71365440-e2a8-5852-ba0a-de1a476a9585
-- title:
--   Model Conjugation: match X
-- statement:
--   The Model Conjugation construction uses the match X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RankZerothComponentEq.lean#L90-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RankZerothComponentEq.lean#L90-L103

import Definitions.hex_0e.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_ModelConjugation
import Definitions.hex_1a.hex_66.Def_Formalism_LocalToGlobal_IndefiniteReal_DiscreteSeriesParameterPos
import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Definitions.hex_41.hex_15.Def_Formalism_LocalToGlobal_IndefiniteReal_RankZerothComponentEq
import Theorems.hex_63.hex_81.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_HStrip_rev
import Theorems.hex_f5.hex_cd.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_Interl_rev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult
open Formalism Formalism.IndefR Formalism.IndefR.ModelConjugation
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.IndefR.ModelConjugation.match_X (D : D7) (M : DSModel (D.sp.Y 0) (parB (tparRec D) 0)) (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
    (v : NumberField.InfinitePlace X.B.I.F) (hN : (D.sp.Y 0).rank = X.B.I.n) :
    (∀ a, M.ε (X.pl v) a = X.B.I.ε v (Fin.rev (finCongr hN a))) ∧
      ∀ a, M.lam (X.pl v) a = -X.B.lam v (Fin.rev (finCongr hN a)) := by sorry
