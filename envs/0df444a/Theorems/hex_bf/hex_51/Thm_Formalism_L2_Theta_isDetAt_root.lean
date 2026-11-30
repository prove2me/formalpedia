-- Prove2me | Theorems.hex_bf.hex_51.Thm_Formalism_L2_Theta_isDetAt_root
-- name    : Formalism.L2.Theta.isDetAt_root
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:22:38.210666+00:00
-- url     : https://prove2.me/theorems/bf51ed4a-920b-55f1-8f28-7193f81feb83
-- title:
--   Theta: is Det At root
-- statement:
--   The Theta construction uses the is Det At root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/BesselHermitianTheta/LemmasWeil.lean#L209-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/BesselHermitianTheta/LemmasWeil.lean#L209-L216

import Definitions.hex_df.hex_82.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeil
import Definitions.hex_1e.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasChr
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory Matrix
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.L2.Theta.isDetAt_root {e : AE D} (he : IsSplitIdem D e) (V : HSp D) (g : GA D V) (hs : SuppAt e V g) (x : (AE D)ˣ)
    (hx : IsDetAt e V g x) : IsDetRoot V g x := by sorry
