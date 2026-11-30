-- Prove2me | Theorems.hex_83.hex_75.Thm_Formalism_MainNotions_LeviCoordinates_admitted_iff_cover_radius
-- name    : Formalism.MainNotions.LeviCoordinates.admitted_iff_cover_radius
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:18:15.351138+00:00
-- url     : https://prove2.me/theorems/8375d2fb-01e6-5314-80a9-42a140ccc882
-- title:
--   Levi Coordinates: admitted iff cover radius
-- statement:
--   The Levi Coordinates construction uses the admitted iff cover radius property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/DedekindResidueLeOfAdmitted.lean#L180-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/DedekindResidueLeOfAdmitted.lean#L180-L181

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_42.hex_aa.Def_Formalism_FlagUnipotentLattices_HalfDifferenceL1Bound
import Definitions.hex_c3.hex_cd.Def_Formalism_FlagUnipotentLattices_CoveringRadius2
import Definitions.hex_ff.hex_dc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_DedekindResidueLeOfAdmitted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData

theorem Formalism.MainNotions.LeviCoordinates.admitted_iff_cover_radius (D : Formalism.BasicNotions.D7) : adm5 D ↔ Formalism.HermitianLatticeCounting.S7.CoveringRadius2 := by sorry
