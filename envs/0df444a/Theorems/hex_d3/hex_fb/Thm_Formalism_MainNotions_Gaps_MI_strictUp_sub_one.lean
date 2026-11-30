-- Prove2me | Theorems.hex_d3.hex_fb.Thm_Formalism_MainNotions_Gaps_MI_strictUp_sub_one
-- name    : Formalism.MainNotions.Gaps.MI.strictUp_sub_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:02:11.031312+00:00
-- url     : https://prove2.me/theorems/d3fb91a1-1c88-5597-99fa-a3e454b70a7a
-- title:
--   MI: strict Up sub one
-- statement:
--   The MI construction uses the strict Up sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/MassIntegralIdx.lean#L69-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/MassIntegralIdx.lean#L69-L78

import Definitions.hex_ff.hex_ee.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_MassIntegralStmt
import Definitions.hex_9c.hex_68.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_MassIntegralIdx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.MI
open Formalism.MainNotions.Inhab Formalism.BasicNotions Formalism.MainNotions.StandardLattice
variable {F : Type} [CommRing F] {k : ℕ}

theorem Formalism.MainNotions.Gaps.MI.strictUp_sub_one {A : Matrix (Fin k) (Fin k) F} (hA : IsUnitri A) :
    StrictUp 1 (A - 1) := by sorry
