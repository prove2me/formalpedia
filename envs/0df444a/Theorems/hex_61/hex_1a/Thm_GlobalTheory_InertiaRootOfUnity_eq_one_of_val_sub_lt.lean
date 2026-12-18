-- Prove2me | Theorems.hex_61.hex_1a.Thm_GlobalTheory_InertiaRootOfUnity_eq_one_of_val_sub_lt
-- name    : GlobalTheory.InertiaRootOfUnity.eq_one_of_val_sub_lt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T10:03:05.296851+00:00
-- url     : https://prove2.me/theorems/611abc90-a095-551a-88b4-3481a8ba1266
-- title:
--   Inertia Root Of Unity: eq one of val sub lt
-- statement:
--   The Inertia Root Of Unity construction uses the eq one of val sub lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/InertiaFixesRootOfUnity.lean#L6-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/InertiaFixesRootOfUnity.lean#L6-L32

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_4a.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InertiaFixesRootOfUnity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.InertiaRootOfUnity

theorem GlobalTheory.InertiaRootOfUnity.eq_one_of_val_sub_lt {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ)
    (N : ℕ) (hN : ¬ w (N : K) < 1) (u : K) (hu : u ^ N = 1) (h : w (u - 1) < 1) : u = 1 := by sorry
