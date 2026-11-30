-- Prove2me | Theorems.hex_cb.hex_84.Thm_Formalism_L2_Theta_norm_idF
-- name    : Formalism.L2.Theta.norm_idF
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:12:09.275746+00:00
-- url     : https://prove2.me/theorems/cb849a3a-289e-524c-a3f8-7587c1d971e2
-- title:
--   Theta: norm id F
-- statement:
--   The Theta construction uses the norm id F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/BesselHermitianTheta/LemmasChr.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/BesselHermitianTheta/LemmasChr.lean#L14-L19

import Definitions.hex_e7.hex_7c.Def_Formalism_LocalToGlobal_BesselHermitianTheta_MinfDensity
import Definitions.hex_1e.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasChr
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

theorem Formalism.L2.Theta.norm_idF (a : (AF D.host.F)ˣ) :
    Units.map (Algebra.norm (AF D.host.F) : AE D →* AF D.host.F) (idF D a) = a ^ 2 := by sorry
