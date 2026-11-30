-- Prove2me | Theorems.hex_b8.hex_c3.Thm_Formalism_DoubleCosetMeasures_P_mem_preimage_leftQuot_mk
-- name    : Formalism.DoubleCosetMeasures.P.mem_preimage_leftQuot_mk
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T00:55:46.949625+00:00
-- url     : https://prove2.me/theorems/b8c3aa3c-961a-4921-a79a-16f387833378
-- title:
--   P: mem preimage left Quot mk
-- statement:
--   The P construction uses the mem preimage left Quot mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DoubleCosetMeasures/LowerUnipotentOrbits/TwoSided.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DoubleCosetMeasures/LowerUnipotentOrbits/TwoSided.lean#L17-L20

import Definitions.hex_c1.hex_68.Def_Formalism_DoubleCosetMeasures_Statement
import Definitions.hex_33.hex_4c.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_TwoSided
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
open MeasureTheory
open Formalism Formalism.DoubleCosetMeasures Formalism.DoubleCosetMeasures.P

theorem Formalism.DoubleCosetMeasures.P.mem_preimage_leftQuot_mk {G : Type} [Group G] (K : Subgroup G) (q : G ⧸ K) (y : G) :
    (y : G ⧸ K) = q ↔ q.out⁻¹ * y ∈ K := by sorry
