-- Prove2me | Theorems.hex_9f.hex_03.Thm_Formalism_L2_Theta_ThetaTied_petC_pos
-- name    : Formalism.L2.Theta.ThetaTied.petC_pos
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:09:27.272389+00:00
-- url     : https://prove2.me/theorems/9f03aeaf-7054-5d3f-b090-49b6cbe6d968
-- title:
--   Theta Tied: pet C pos
-- statement:
--   The Theta Tied construction uses the pet C pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/BesselHermitianTheta/MinfDensity.lean#L79-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/BesselHermitianTheta/MinfDensity.lean#L79-L80

import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_2d.hex_e6.Def_Formalism_LocalToGlobal_BesselHermitianTheta_NoncompactGapAtLeastRange
import Definitions.hex_e7.hex_7c.Def_Formalism_LocalToGlobal_BesselHermitianTheta_MinfDensity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.Theta.ThetaTied.petC_pos {D : D7} {X : ThetaX D} (T : ThetaTied D X) (V : HSp D) : 0 < T.petC V := by sorry
