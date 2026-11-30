-- Prove2me | Theorems.hex_80.hex_1f.Thm_Formalism_ExponentWindows_key_scalar
-- name    : Formalism.ExponentWindows.key_scalar
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T19:31:51.78697+00:00
-- url     : https://prove2.me/theorems/801f80c2-ed94-5942-950c-cd40df11e44a
-- title:
--   Exponent Windows: key scalar
-- statement:
--   The Exponent Windows construction uses the key scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LinExtEqZeroOfMemExt.lean#L471-L495
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LinExtEqZeroOfMemExt.lean#L471-L495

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

theorem Formalism.ExponentWindows.key_scalar (ϖ : O) (hϖ : Irreducible ϖ) (P₀ P₁ G R₀ α β g h z₀ : PowerSeries O)
    (c k n N : ℕ) (δ : O) (hs : IsSat ϖ P₀) (hcop : CoprimeRat ϖ P₀ R₀) (hG : G ≠ 0)
    (hα : P₁ = C (ϖ ^ c) * α + P₀ * β) (hnot : P₁ ∉ Ideal.span {C (ϖ ^ (c + 1)), P₀})
    (hrel : C (ϖ ^ N) * (C (ϖ ^ k) * (G * R₀ * (C (ϖ ^ n) * g + P₁ * h)) - G * R₀ * P₁ * C δ) =
      G * P₀ * z₀) :
    ϖ ^ (k + min n c) ∣ ϖ ^ c * δ := by sorry
