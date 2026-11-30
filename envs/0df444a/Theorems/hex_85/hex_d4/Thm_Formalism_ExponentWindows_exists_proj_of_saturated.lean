-- Prove2me | Theorems.hex_85.hex_d4.Thm_Formalism_ExponentWindows_exists_proj_of_saturated
-- name    : Formalism.ExponentWindows.exists_proj_of_saturated
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T19:30:51.34681+00:00
-- url     : https://prove2.me/theorems/85d422ed-d990-4994-9572-1919c39acbae
-- title:
--   Exponent Windows: exists proj of saturated
-- statement:
--   The Exponent Windows construction uses the exists proj of saturated property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LinExtEqZeroOfMemExt.lean#L316-L327
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LinExtEqZeroOfMemExt.lean#L316-L327

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_b6.hex_3f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LinExtEqZeroOfMemExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
open PowerSeries
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r : ℕ}

theorem Formalism.ExponentWindows.exists_proj_of_saturated (ϖ : O) (hϖ : Irreducible ϖ) (V : Submodule O (Fin r → O))
    (hV : Saturated ϖ V) :
    ∃ f : (Fin r → O) →ₗ[O] (Fin r → O), (∀ v ∈ V, f v = 0) ∧ (∀ v, v - f v ∈ V) := by sorry
