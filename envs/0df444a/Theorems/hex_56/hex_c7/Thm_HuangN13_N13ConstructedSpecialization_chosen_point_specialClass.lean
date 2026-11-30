-- Prove2me | Theorems.hex_56.hex_c7.Thm_HuangN13_N13ConstructedSpecialization_chosen_point_specialClass
-- name    : HuangN13.N13ConstructedSpecialization.chosen_point_specialClass
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-30T16:14:23.320635+00:00
-- url     : https://prove2.me/theorems/56c722a8-d330-487d-9e25-7619cb6674cf
-- title:
--   chosen point specialClass
-- statement:
--   Exact transplant of the original proof of MazurProof.N13ConstructedSpecialization.chosen_point_specialClass from the FLT N13 development. Supporting original lemmas are replayed verbatim; lemmas already published as HuangN13 nodes are used through those nodes.
-- source:
--   Xiang Huang, Apache-2.0. Original FLT source at https://github.com/xiangyazi24/FLT/tree/51bbb4f191ad0d3753b87123635c100a638ae580/FLT/Assumptions/MazurProof. Exact compiler-boundary source ranges and hashes are recorded in metadata.json; original-file line mapping is not asserted. Target flattened unit21 lines4030–4042, command SHA-256 85c1bf6fab050451e838ee396e7792661d42f9bba6a0344c0e65a6cdd98a183e.

import Mathlib
import Definitions.hex_17.hex_d4.Def_MazurN13_L4
import Definitions.hex_41.hex_49.Def_HuangN13_ChooserSmallStatementCore
import Definitions.hex_f7.hex_5d.Def_HuangN13_InfinityMultiplicityCore
import Definitions.hex_f1.hex_17.Def_HuangN13_IntegralInfinityComparisonCore
import Definitions.hex_c3.hex_f2.Def_HuangN13_IntegralTensorDataCore
import Definitions.hex_9d.hex_55.Def_HuangN13_PrimitiveAffineComparisonCore
import Definitions.hex_a1.hex_e5.Def_HuangN13_SeparationDataCore
import Definitions.hex_82.hex_e7.Def_HuangN13_SpecialComparisonCore
import Definitions.hex_03.hex_3d.Def_HuangN13_VerticalGraphStatementCore

set_option autoImplicit false
open Polynomial

theorem HuangN13.N13ConstructedSpecialization.chosen_point_specialClass (P : MazurProof.N13RationalPointEndgame.RationalCurvePoint) :
    (MazurProof.N13CalibratedChooser.choose (MazurProof.N13RationalPointEndgame.rationalAbel P)).toSpecialPic =
      MazurProof.N13RationalPointEndgame.specialPointClass (MazurProof.N13ProperCurveReduction.reduceCurve P) := by sorry
