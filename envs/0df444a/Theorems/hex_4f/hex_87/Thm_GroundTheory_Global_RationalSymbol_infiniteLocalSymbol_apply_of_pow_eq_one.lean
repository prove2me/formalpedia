-- Prove2me | Theorems.hex_4f.hex_87.Thm_GroundTheory_Global_RationalSymbol_infiniteLocalSymbol_apply_of_pow_eq_one
-- name    : GroundTheory.Global.RationalSymbol.infiniteLocalSymbol_apply_of_pow_eq_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:37:41.251597+00:00
-- url     : https://prove2.me/theorems/4f872b1d-a2e2-5817-8007-2a75f0096933
-- title:
--   Rational Symbol: infinite Local Symbol apply of pow eq one
-- statement:
--   The Rational Symbol construction uses the infinite Local Symbol apply of pow eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/RationalDiagonal.lean#L34-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/RationalDiagonal.lean#L34-L43

import Mathlib
import Definitions.hex_29.hex_71.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalLocal
import Definitions.hex_68.hex_85.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeIdeleNormLeKerIdeleSymbol
import Definitions.hex_b0.hex_64.Def_GroundTheory_GlobalFields_IdeleGroups_Rational
import Definitions.hex_22.hex_49.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalDiagonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup
noncomputable section
open GroundTheory.Global.RationalSymbol
attribute [local instance] galCommGroup
variable {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]
variable (L) [IsMulCommutative (L ≃ₐ[ℚ] L)]

theorem GroundTheory.Global.RationalSymbol.infiniteLocalSymbol_apply_of_pow_eq_one (w : InfinitePlace ℚ) (x : w.Completionˣ) {ζ : L}
    {n : ℕ} (hn : n ≠ 0) (hζ : ζ ^ n = 1) :
    infiniteLocalSymbol L w x ζ =
      if InfinitePlace.Completion.extensionEmbeddingOfIsReal
        (RationalIdeles.isReal_infinitePlace w) x < 0 then ζ⁻¹ else ζ := by sorry
