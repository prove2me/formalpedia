-- Prove2me | Theorems.hex_79.hex_8e.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_mem_kerSub_coe
-- name    : Formalism.MainNotions.N.Pv.LocalLengthBound.mem_kerSub_coe
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:20:13.227141+00:00
-- url     : https://prove2.me/theorems/798e3ea4-054a-5159-ad92-e3da929db24c
-- title:
--   Local Length Bound: mem ker Sub coe
-- statement:
--   The Local Length Bound construction uses the mem ker Sub coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/MemZeroSubCoe.lean#L31-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/MemZeroSubCoe.lean#L31-L35

import Definitions.hex_25.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeBoundsOfThreeParts
import Definitions.hex_65.hex_b2.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_MemZeroSubCoe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Module Formalism.MainNotions.RamifiedCoefficientChains.S9
variable {O : Type} [CommRing O] {FF : Type} [AddCommGroup FF] [Module O FF]

theorem Formalism.MainNotions.N.Pv.LocalLengthBound.mem_kerSub_coe (A : Submodule O FF) {M : Type} [AddCommGroup M] [Module O M]
    (w : ↥A →ₗ[O] M) (Y : Submodule O M) (x : ↥A) :
    (x : FF) ∈ kerSub A w Y ↔ w x ∈ Y := by sorry
