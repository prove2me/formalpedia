-- Prove2me | Theorems.hex_98.hex_e2.Thm_GroundTheory_Global_absNorm_rpow_neg_le_half
-- name    : GroundTheory.Global.absNorm_rpow_neg_le_half
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T22:48:18.004998+00:00
-- url     : https://prove2.me/theorems/98e2f295-4f9f-5269-aa64-d8e576d26799
-- title:
--   Global: abs Norm rpow neg le half
-- statement:
--   The Global construction uses the abs Norm rpow neg le half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/Series.lean#L123-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/Series.lean#L123-L131

import Mathlib
import Definitions.hex_6c.hex_cc.Def_GroundTheory_GlobalFields_Artin_MemInvariantsCompSubtypeIff
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_b6.hex_60.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingPrimes
import Definitions.hex_f7.hex_cf.Def_GroundTheory_GlobalFields_Artin_Series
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
open IsDedekindDomain NumberField Filter Topology ComplexConjugate
open GroundTheory GroundTheory.Global
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem GroundTheory.Global.absNorm_rpow_neg_le_half (v : HeightOneSpectrum (𝓞 K)) {σ : ℝ} (hσ : 1 ≤ σ) :
    (Ideal.absNorm v.asIdeal : ℝ) ^ (-σ) ≤ 1 / 2 := by sorry
