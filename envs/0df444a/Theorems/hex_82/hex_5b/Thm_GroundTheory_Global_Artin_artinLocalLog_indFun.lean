-- Prove2me | Theorems.hex_82.hex_5b.Thm_GroundTheory_Global_Artin_artinLocalLog_indFun
-- name    : GroundTheory.Global.Artin.artinLocalLog_indFun
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:59:46.669484+00:00
-- url     : https://prove2.me/theorems/825b79b2-2449-5461-b51c-598a0a296802
-- title:
--   Artin: artin Local Log ind Fun
-- statement:
--   The Artin construction uses the artin Local Log ind Fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/InductionLocal.lean#L76-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/InductionLocal.lean#L76-L156

import Mathlib
import Definitions.hex_24.hex_e3.Def_GroundTheory_GlobalFields_Artin_InductionFrobenius
import Definitions.hex_f7.hex_cf.Def_GroundTheory_GlobalFields_Artin_Series
import Definitions.hex_fb.hex_69.Def_GroundTheory_GlobalFields_Artin_InflationTower
import Definitions.hex_7d.hex_00.Def_GroundTheory_GlobalFields_Artin_InductionLocal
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

theorem GroundTheory.Global.Artin.artinLocalLog_indFun [Fintype Gal(L/K)] [Fintype H] {f : H → ℂ} (hf : IsClassFun f)
    {s : ℂ} (hs : 1 < s.re) (v : HeightOneSpectrum (𝓞 K)) :
    artinLocalLog K L (indFun H.subtype f) s v =
      ∑ q : DoubleCoset.Quotient (H : Set Gal(L/K))
          (MulAction.stabilizer Gal(L/K) (placeAbove (L := L) v).asIdeal),
        artinLocalLog (fixedField H) L (fixedFieldFun H f) s
          (subfieldPlace H (placeAbove (L := L) v) q.out) := by sorry
