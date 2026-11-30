-- Prove2me | Theorems.hex_d3.hex_8a.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_mem_kerSub
-- name    : Formalism.MainNotions.N.Pv.LocalLengthBound.mem_kerSub
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:20:13.890497+00:00
-- url     : https://prove2.me/theorems/d38aec75-68a8-5689-b154-650f41c6b95e
-- title:
--   Local Length Bound: mem ker Sub
-- statement:
--   The Local Length Bound construction uses the mem ker Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/MemZeroSubCoe.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/MemZeroSubCoe.lean#L17-L24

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

theorem Formalism.MainNotions.N.Pv.LocalLengthBound.mem_kerSub (A : Submodule O FF) {M : Type} [AddCommGroup M] [Module O M]
    (w : ↥A →ₗ[O] M) (Y : Submodule O M) (x : FF) :
    x ∈ kerSub A w Y ↔ ∃ h : x ∈ A, w ⟨x, h⟩ ∈ Y := by sorry
