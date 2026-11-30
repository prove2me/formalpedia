-- Prove2me | Theorems.hex_74.hex_49.Thm_LateralTheory_E_AICExtPf_step_has_root
-- name    : LateralTheory.E.AICExtPf.step_has_root
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:53:14.299524+00:00
-- url     : https://prove2.me/theorems/74491a95-f502-461c-8a3b-bbafc2459637
-- title:
--   AICExt Pf: step has root
-- statement:
--   The AICExt Pf construction uses the step has root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AdjoinRootExtension/AdjoinRootOfInjective.lean#L102-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AdjoinRootExtension/AdjoinRootOfInjective.lean#L102-L104

import Mathlib
import Definitions.hex_14.hex_d0.Def_Development_EtaleCohomology_EtaleSheaves_AdjoinRootExtension_AdjoinRootOfInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.AICExtPf
universe u
variable (R : Type u) [CommRing R]

theorem LateralTheory.E.AICExtPf.step_has_root (p : R[X]) (hp : p.Monic) (hd : 0 < p.natDegree) :
    ∃ a : StepRing R, (p.map (stepHom R)).eval a = 0 := by sorry
