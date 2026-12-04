-- Prove2me | Theorems.hex_56.hex_ac.Thm_GroundTheory_Global_exists_ord_eq_one_valued
-- name    : GroundTheory.Global.exists_ord_eq_one_valued
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T08:27:53.761084+00:00
-- url     : https://prove2.me/theorems/56accc1c-5dac-50a3-ba88-14414d416259
-- title:
--   Global: exists ord eq one valued
-- statement:
--   The Global construction uses the exists ord eq one valued property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/RayClassFieldLocal.lean#L140-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/RayClassFieldLocal.lean#L140-L145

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
variable {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

theorem GroundTheory.Global.exists_ord_eq_one_valued :
    ∃ π : (v.adicCompletion K)ˣ, ord (π : v.adicCompletion K) = 1 ∧
      Valued.v (π : v.adicCompletion K) = exp (-1 : ℤ) := by sorry
