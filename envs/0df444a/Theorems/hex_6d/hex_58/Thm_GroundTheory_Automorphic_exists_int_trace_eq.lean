-- Prove2me | Theorems.hex_6d.hex_58.Thm_GroundTheory_Automorphic_exists_int_trace_eq
-- name    : GroundTheory.Automorphic.exists_int_trace_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:13:17.000854+00:00
-- url     : https://prove2.me/theorems/6d5884ed-3e99-5596-8d34-73cc3d0d2ee4
-- title:
--   Automorphic: exists int trace eq
-- statement:
--   The Automorphic construction uses the exists int trace eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DefiniteClassNumber/Finiteness.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DefiniteClassNumber/Finiteness.lean#L14-L15

import Mathlib
import Definitions.hex_83.hex_75.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_Reconstruction
import Definitions.hex_64.hex_fc.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_Finiteness
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Module Matrix TensorProduct NumberField NumberField.InfinitePlace
variable {K : Type*} [Field K] [NumberField K]

theorem GroundTheory.Automorphic.exists_int_trace_eq {t : K} (ht : IsIntegral ℤ t) : ∃ n : ℤ, Algebra.trace ℚ K t = n := by sorry
