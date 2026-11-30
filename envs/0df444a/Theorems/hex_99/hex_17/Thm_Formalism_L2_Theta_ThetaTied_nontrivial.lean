-- Prove2me | Theorems.hex_99.hex_17.Thm_Formalism_L2_Theta_ThetaTied_nontrivial
-- name    : Formalism.L2.Theta.ThetaTied.nontrivial
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:24:41.888308+00:00
-- url     : https://prove2.me/theorems/99175c6a-f525-59f6-b496-f329568201d9
-- title:
--   Theta Tied: nontrivial
-- statement:
--   The Theta Tied construction uses the nontrivial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/BesselHermitianTheta/Lemmas.lean#L92-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/BesselHermitianTheta/Lemmas.lean#L92-L98

import Definitions.hex_bb.hex_5f.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedSmooth
import Definitions.hex_c7.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_Lemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.L2.Theta.ThetaTied.nontrivial {X : ThetaX D} (T : ThetaTied D X) (sm : ThetaSmoothnessCondition T) (V : HSp D) (h1 : V.SigOK) :
    Nontrivial (X.AF V) := by sorry
