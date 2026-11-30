-- Prove2me | Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
-- name    : Formalism.L2.Th1.A.IsDer.map_mul
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T02:01:19.86373+00:00
-- url     : https://prove2.me/theorems/62a1912a-a741-4368-a0cf-29a266b65312
-- title:
--   Is Der: map mul
-- statement:
--   The Is Der construction uses the map mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/WeierstrassTwoTorsion/WeierstrassSubstitution/FlowBasic.lean#L13-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/WeierstrassTwoTorsion/WeierstrassSubstitution/FlowBasic.lean#L13-L13

import Definitions.hex_45.hex_ba.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_StatementF
import Definitions.hex_e6.hex_90.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_FlowBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.A
open Formalism.L2.Th1.A.IsDer
variable {A : Type u} [CommRing A] {D : A → A}

theorem Formalism.L2.Th1.A.IsDer.map_mul (h : IsDer D) (a b : A) : D (a * b) = a * D b + b * D a := by sorry
