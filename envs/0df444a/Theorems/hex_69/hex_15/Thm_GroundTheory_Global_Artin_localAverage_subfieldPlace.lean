-- Prove2me | Theorems.hex_69.hex_15.Thm_GroundTheory_Global_Artin_localAverage_subfieldPlace
-- name    : GroundTheory.Global.Artin.localAverage_subfieldPlace
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:59:57.371563+00:00
-- url     : https://prove2.me/theorems/6915cf24-09b2-5b1c-a2b9-05bd1f4ed4c8
-- title:
--   Artin: local Average subfield Place
-- statement:
--   The Artin construction uses the local Average subfield Place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/InductionLocal.lean#L50-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/InductionLocal.lean#L50-L61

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

theorem GroundTheory.Global.Artin.localAverage_subfieldPlace {f : H → ℂ} (hf : IsClassFun f) (w : HeightOneSpectrum (𝓞 L))
    (x : Gal(L/K)) (φx : H) (hφx : IsArithFrobAt (𝓞 (fixedField H)) φx (x • w.asIdeal))
    [Fintype ((MulAut.conj x • w.asIdeal.inertia Gal(L/K) : Subgroup Gal(L/K)).subgroupOf H)]
    (k : ℕ) :
    localAverage L (subfieldPlace H w x) (fixedFieldFun H f) k =
      cosetAvg ((MulAut.conj x • w.asIdeal.inertia Gal(L/K) : Subgroup Gal(L/K)).subgroupOf H)
        φx f k := by sorry
