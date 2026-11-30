-- Prove2me | Theorems.hex_b2.hex_ee.Thm_Formalism_ThetaLiftIndependence_classRepsDefinite
-- name    : Formalism.ThetaLiftIndependence.classRepsDefinite
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T01:42:12.600408+00:00
-- url     : https://prove2.me/theorems/b2eecf74-5e27-4a8f-9c39-42b15f1aeb86
-- title:
--   Theta Lift Independence: class Reps Definite
-- statement:
--   The Theta Lift Independence construction uses the class Reps Definite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLiftIndependence/ThetaOrbitSums/ClassRepsDefinite.lean#L82-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLiftIndependence/ThetaOrbitSums/ClassRepsDefinite.lean#L82-L104

import Definitions.hex_fa.hex_ab.Def_Formalism_ThetaLiftIndependence_Statement
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_7b.hex_a6.Def_Formalism_ThetaLiftIndependence_ThetaOrbitSums_LatLiftIndep
import Definitions.hex_4d.hex_de.Def_Formalism_ThetaLiftIndependence_ThetaOrbitSums_ClassRepsDefinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ThetaLiftIndependence
open Formalism.HermitianLatticesTheory LatticeLiftIndependence DefiniteClassRepresentatives

theorem Formalism.ThetaLiftIndependence.classRepsDefinite : ClassRepsDefinite := by sorry
