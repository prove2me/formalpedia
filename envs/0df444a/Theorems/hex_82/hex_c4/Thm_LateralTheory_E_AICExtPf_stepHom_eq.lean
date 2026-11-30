-- Prove2me | Theorems.hex_82.hex_c4.Thm_LateralTheory_E_AICExtPf_stepHom_eq
-- name    : LateralTheory.E.AICExtPf.stepHom_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:19:09.000271+00:00
-- url     : https://prove2.me/theorems/82c4ecf7-1570-42fa-9dd7-93f792d6b9a0
-- title:
--   AICExt Pf: step Hom eq
-- statement:
--   The AICExt Pf construction uses the step Hom eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AdjoinRootExtension/AdjoinRootOfInjective.lean#L21-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AdjoinRootExtension/AdjoinRootOfInjective.lean#L21-L21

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

theorem LateralTheory.E.AICExtPf.stepHom_eq : stepHom R = (Ideal.Quotient.mk (stepIdeal R)).comp MvPolynomial.C := by sorry
