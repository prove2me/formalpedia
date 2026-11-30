-- Prove2me | Theorems.hex_c5.hex_da.Thm_GroundTheory_Global_pow_finrank_mem_range_finiteLocalNorm
-- name    : GroundTheory.Global.pow_finrank_mem_range_finiteLocalNorm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:51:46.203693+00:00
-- url     : https://prove2.me/theorems/c5da44ff-8b5b-5cda-adf8-9a77036a309e
-- title:
--   Global: pow finrank mem range finite Local Norm
-- statement:
--   The Global construction uses the pow finrank mem range finite Local Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/SecondInequality/PowFinrankMemRangeInfiniteLocalNorm.lean#L70-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/SecondInequality/PowFinrankMemRangeInfiniteLocalNorm.lean#L70-L79

import Mathlib
import Definitions.hex_94.hex_58.Def_GroundTheory_GlobalFields_SecondInequality_Statement
import Definitions.hex_12.hex_c7.Def_GroundTheory_GlobalFields_KummerTheory_KummerIndexLemma
import Definitions.hex_65.hex_77.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNormsEverywhere
import Definitions.hex_f4.hex_c5.Def_GroundTheory_GlobalFields_ExistenceTheorem_LocalPowers
import Definitions.hex_9e.hex_dc.Def_GroundTheory_GlobalFields_SecondInequality_PowFinrankMemRangeInfiniteLocalNorm
import Theorems.hex_fb.hex_45.Thm_GroundTheory_Global_KummerIndex_pow_finrank_mem_range_finiteLocalNorm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Global
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Module IntermediateField
open GroundTheory.ProfCoh IdeleGroup IdeleNorm SemiLocal
open scoped TensorProduct NumberField.LiesOver
variable {K : Type*} [Field K] [NumberField K] {L : Type*} [Field L] [NumberField L] [Algebra K L]

theorem GroundTheory.Global.pow_finrank_mem_range_finiteLocalNorm (v : HeightOneSpectrum (𝓞 K))
    (y : (v.adicCompletion K)ˣ) : y ^ finrank K L ∈ (finiteLocalNorm L v).range := by sorry
