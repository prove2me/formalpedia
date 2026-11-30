-- Prove2me | Theorems.hex_7b.hex_66.Thm_Formalism_rint_of_abs
-- name    : Formalism.rint_of_abs
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T07:07:58.434196+00:00
-- url     : https://prove2.me/theorems/7b668167-d16e-4484-9652-9919051170bb
-- title:
--   Formalism: rint of abs
-- statement:
--   The Formalism construction uses the rint of abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ZetaNonvanishing/Assembly.lean#L73-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ZetaNonvanishing/Assembly.lean#L73-L79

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

theorem Formalism.rint_of_abs (f : ℝ → ℝ) (hf : Measurable f) (σ : ℝ)
    (hI : IntegrableOn (fun x : ℝ => |f x| * x ^ (-σ - 1)) (Ioi 1)) :
    IntegrableOn (fun x : ℝ => f x * x ^ (-σ - 1)) (Ioi 1) := by sorry
