-- Prove2me | Theorems.hex_71.hex_09.Thm_GroundTheory_Global_splitsCompletely_iff_localSymbol_eq_one
-- name    : GroundTheory.Global.splitsCompletely_iff_localSymbol_eq_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:02:43.893665+00:00
-- url     : https://prove2.me/theorems/7109d1f9-08bb-5d00-a341-a6a24d745dc0
-- title:
--   Global: splits Completely iff local Symbol eq one
-- statement:
--   The Global construction uses the splits Completely iff local Symbol eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/RayClassFieldLocal.lean#L174-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/RayClassFieldLocal.lean#L174-L191

import Mathlib
import Definitions.hex_02.hex_6d.Def_GroundTheory_GlobalFields_GlobalReciprocity_Frobenius
import Definitions.hex_8b.hex_f5.Def_GroundTheory_GlobalFields_GlobalReciprocity_LocalSurjective
import Definitions.hex_f0.hex_89.Def_GroundTheory_GlobalFields_KummerTheory_Splitting
import Definitions.hex_3a.hex_2f.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassFieldLocal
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
open IsDedekindDomain NumberField ValuativeRel GroundTheory.LocalField SemiLocal WithZero
open scoped Pointwise
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] [IsMulCommutative (L ≃ₐ[K] L)] (v : HeightOneSpectrum (𝓞 K))

theorem GroundTheory.Global.splitsCompletely_iff_localSymbol_eq_one :
    SplitsCompletely L v ↔ ∀ x : (v.adicCompletion K)ˣ, localSymbol L v x = 1 := by sorry
