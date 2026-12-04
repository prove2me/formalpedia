-- Prove2me | Theorems.hex_71.hex_77.Thm_GroundTheory_Global_Artin_tsum_under_eq_sum
-- name    : GroundTheory.Global.Artin.tsum_under_eq_sum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:44:14.415759+00:00
-- url     : https://prove2.me/theorems/7177b35f-175a-5eab-9c5f-a648e5e00c71
-- title:
--   Artin: tsum under eq sum
-- statement:
--   The Artin construction uses the tsum under eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/Induction.lean#L24-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/Induction.lean#L24-L39

import Mathlib
import Definitions.hex_7d.hex_00.Def_GroundTheory_GlobalFields_Artin_InductionLocal
import Definitions.hex_4a.hex_20.Def_GroundTheory_GlobalFields_Artin_Induction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open scoped Pointwise
open NumberField IsDedekindDomain IntermediateField GroundTheory.LocalField
open GroundTheory GroundTheory.Global GroundTheory.Global.Artin
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] (H : Subgroup Gal(L/K))
open Classical

theorem GroundTheory.Global.Artin.tsum_under_eq_sum (v : HeightOneSpectrum (𝓞 K))
    (g : HeightOneSpectrum (𝓞 (fixedField H)) → ℂ) :
    ∑' c : {u : HeightOneSpectrum (𝓞 (fixedField H)) // u.under (𝓞 K) = v}, g c =
      ∑ q : DoubleCoset.Quotient (H : Set Gal(L/K))
          (MulAction.stabilizer Gal(L/K) (placeAbove (L := L) v).asIdeal),
        g (subfieldPlace H (placeAbove (L := L) v) q.out) := by sorry
