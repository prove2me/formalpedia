-- Prove2me | Theorems.hex_62.hex_f9.Thm_Formalism_int_abs_rpow
-- name    : Formalism.int_abs_rpow
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T17:14:50.667646+00:00
-- url     : https://prove2.me/theorems/62f956f6-373b-4942-b304-4eb8df178f31
-- title:
--   Formalism: int abs rpow
-- statement:
--   The Formalism construction uses the int abs rpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ZetaNonvanishing/Assembly.lean#L81-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ZetaNonvanishing/Assembly.lean#L81-L85

import Definitions.hex_f4.hex_6a.Def_Formalism_ZetaRealNonvanish
import Definitions.hex_42.hex_2a.Def_Formalism_ZetaNonvanishing_Assembly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex MeasureTheory Set Filter Topology
noncomputable section
open Formalism

theorem Formalism.int_abs_rpow (h5 : MellinElem) {a σ : ℝ} (h : a < σ) :
    IntegrableOn (fun x : ℝ => |x ^ a| * x ^ (-σ - 1)) (Ioi 1) := by sorry
