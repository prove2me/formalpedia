-- Prove2me | Theorems.hex_90.hex_5a.Thm_LateralTheory_CohomologicalPurity_Hz_std_deriv
-- name    : LateralTheory.CohomologicalPurity.Hz.std_deriv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:45:47.943885+00:00
-- url     : https://prove2.me/theorems/905a836a-90e2-59de-befe-d2526367e3f7
-- title:
--   Hz: std deriv
-- statement:
--   The Hz construction uses the std deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafRootStdPf.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafRootStdPf.lean#L21-L25

import Definitions.hex_34.hex_6e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafRootPf
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.RingHom.Etale
import Definitions.hex_60.hex_e9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafRootStdPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Hz

theorem LateralTheory.CohomologicalPurity.Hz.std_deriv {A : Type} [CommRing A] (f : A[X]) (a : A) :
    f.derivative.eval a = (f /ₘ (X - C a)).eval a := by sorry
