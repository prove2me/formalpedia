-- Prove2me | Theorems.hex_c3.hex_ce.Thm_GroundTheory_Global_exists_localSymbol_eq
-- name    : GroundTheory.Global.exists_localSymbol_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T09:05:11.151154+00:00
-- url     : https://prove2.me/theorems/c3ce7e6b-b984-5481-a1fa-2b7694bf9164
-- title:
--   Global: exists local Symbol eq
-- statement:
--   The Global construction uses the exists local Symbol eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalReciprocity/LocalSurjective.lean#L32-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalReciprocity/LocalSurjective.lean#L32-L40

import Mathlib
import Definitions.hex_99.hex_21.Def_GroundTheory_GlobalFields_NormResidueSymbol_FunctorialFinite
import Definitions.hex_8b.hex_f5.Def_GroundTheory_GlobalFields_GlobalReciprocity_LocalSurjective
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
open IsDedekindDomain NumberField SemiLocal AdeleBaseChange IdeleGroup
open scoped Pointwise
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {L : Type*} [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] [IsMulCommutative (L ≃ₐ[K] L)] (v : HeightOneSpectrum (𝓞 K))

theorem GroundTheory.Global.exists_localSymbol_eq (w : PlacesOver L v) {τ : L ≃ₐ[K] L}
    (hτ : τ ∈ MulAction.stabilizer (L ≃ₐ[K] L) w.1.asIdeal) :
    ∃ x : (v.adicCompletion K)ˣ, localSymbol L v x = τ := by sorry
