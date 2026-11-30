-- Prove2me | Theorems.hex_d0.hex_93.Thm_GlobalTheory_MeetsGen_uup_eq_one_of_le_one
-- name    : GlobalTheory.MeetsGen.uup_eq_one_of_le_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:07:36.902075+00:00
-- url     : https://prove2.me/theorems/d093c362-563a-5ff8-8eb9-a4325b788fe9
-- title:
--   Meets Gen: uup eq one of le one
-- statement:
--   The Meets Gen construction uses the uup eq one of le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UupEqOneOfLeOne.lean#L18-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UupEqOneOfLeOne.lean#L18-L26

import Mathlib
import Definitions.hex_cd.hex_39.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_ExpDefs
import Definitions.hex_78.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UupEqOneOfLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MeetsGen

theorem GlobalTheory.MeetsGen.uup_eq_one_of_le_one {ι : Type} [Fintype ι] (p : ι → ℕ) (r : ℕ) (hr : r ≤ 1) (u : Formalism.L2.NX.GProd p r)
    (hu : u ∈ Formalism.L2.NX.Uup p r) : u = 1 := by sorry
