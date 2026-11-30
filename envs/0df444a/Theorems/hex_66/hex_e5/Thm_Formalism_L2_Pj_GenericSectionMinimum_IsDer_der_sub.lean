-- Prove2me | Theorems.hex_66.hex_e5.Thm_Formalism_L2_Pj_GenericSectionMinimum_IsDer_der_sub
-- name    : Formalism.L2.Pj.GenericSectionMinimum.IsDer.der_sub
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T08:44:29.487332+00:00
-- url     : https://prove2.me/theorems/66e549e3-6178-48de-8d80-e20acc257308
-- title:
--   Is Der: der sub
-- statement:
--   The Is Der construction uses the der sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/PowMapMemOfPowMulMem.lean#L32-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/PowMapMemOfPowMulMem.lean#L32-L33

import Mathlib
import Definitions.hex_66.hex_f4.Def_Formalism_LocalToGlobal_ProjectiveLattices_PowMapMemOfPowMulMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.GenericSectionMinimum
open Formalism.L2.Pj.GenericSectionMinimum.IsDer
variable {A : Type*} [CommRing A] {δ : A → A}

theorem Formalism.L2.Pj.GenericSectionMinimum.IsDer.der_sub (h : IsDer δ) (x y : A) : δ (x - y) = δ x - δ y := by sorry
