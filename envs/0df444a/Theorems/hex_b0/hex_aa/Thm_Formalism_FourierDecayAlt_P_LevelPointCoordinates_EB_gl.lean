-- Prove2me | Theorems.hex_b0.hex_aa.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_EB_gl
-- name    : Formalism.FourierDecayAlt.P.LevelPointCoordinates.EB_gl
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:27:12.429422+00:00
-- url     : https://prove2.me/theorems/b0aa785c-a911-55d8-9c45-24f08a21ff34
-- title:
--   Level Point Coordinates: EB gl
-- statement:
--   The Level Point Coordinates construction uses the EB gl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/EventuallyLevelPointMemOpen.lean#L31-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/EventuallyLevelPointMemOpen.lean#L31-L43

import Definitions.hex_6c.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftRuleLevelPoint
import Definitions.hex_68.hex_6f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RdVOfEq
import Definitions.hex_62.hex_6a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RootVectorActionCutoff
import Definitions.hex_b2.hex_30.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGHead
import Definitions.hex_3a.hex_c0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AestronglyMeasurableGermIntegrand
import Definitions.hex_4d.hex_c7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EventuallyLevelPointMemOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LevelPointCoordinates
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.Qx5
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {D : Set (Q.Mx k r)}

theorem Formalism.FourierDecayAlt.P.LevelPointCoordinates.EB_gl (hD : IsOpen D) : GlRel (EB (E := E) hD) := by sorry
