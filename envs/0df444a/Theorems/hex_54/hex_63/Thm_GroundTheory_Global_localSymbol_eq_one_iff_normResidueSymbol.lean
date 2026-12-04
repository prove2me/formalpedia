-- Prove2me | Theorems.hex_54.hex_63.Thm_GroundTheory_Global_localSymbol_eq_one_iff_normResidueSymbol
-- name    : GroundTheory.Global.localSymbol_eq_one_iff_normResidueSymbol
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:59:33.094608+00:00
-- url     : https://prove2.me/theorems/5463ca3c-7533-503c-bc7c-c99ead46973b
-- title:
--   Global: local Symbol eq one iff norm Residue Symbol
-- statement:
--   The Global construction uses the local Symbol eq one iff norm Residue Symbol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/RayClassFieldLocal.lean#L164-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/RayClassFieldLocal.lean#L164-L172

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

theorem GroundTheory.Global.localSymbol_eq_one_iff_normResidueSymbol (w : PlacesOver L v) (x : (v.adicCompletion K)ˣ) :
    localSymbol L v x = 1 ↔
      normResidueSymbol (v.adicCompletion K) (w.1.adicCompletion L) x = 1 := by sorry
