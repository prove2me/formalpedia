-- Prove2me | Theorems.hex_82.hex_58.Thm_GroundTheory_Global_Artin_under_eq_iff_liesOver
-- name    : GroundTheory.Global.Artin.under_eq_iff_liesOver
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T05:40:11.877999+00:00
-- url     : https://prove2.me/theorems/82586a04-c00b-544c-ba12-67157eaa95de
-- title:
--   Artin: under eq iff lies Over
-- statement:
--   The Artin construction uses the under eq iff lies Over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/Induction.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/Induction.lean#L17-L20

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
omit [NumberField K] [NumberField L] [IsGalois K L]

theorem GroundTheory.Global.Artin.under_eq_iff_liesOver (v : HeightOneSpectrum (𝓞 K))
    (u : HeightOneSpectrum (𝓞 (fixedField H))) :
    u.under (𝓞 K) = v ↔ u.asIdeal.LiesOver v.asIdeal := by sorry
