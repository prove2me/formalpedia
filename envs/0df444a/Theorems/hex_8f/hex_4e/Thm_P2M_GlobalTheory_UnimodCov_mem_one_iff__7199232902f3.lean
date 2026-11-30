-- Prove2me | Theorems.hex_8f.hex_4e.Thm_P2M_GlobalTheory_UnimodCov_mem_one_iff__7199232902f3
-- name    : P2M_GlobalTheory_UnimodCov_mem_one_iff__7199232902f3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:15:17.442297+00:00
-- url     : https://prove2.me/theorems/8f4ee2dd-270f-5d35-85ca-e03553dcb373
-- title:
--   P2 M Global Theory Unimod Cov mem one iff  7199232902f3: P2 M Global Theory Unimod Cov mem one iff  7199232902f3
-- statement:
--   The P2 M Global Theory Unimod Cov mem one iff  7199232902f3 construction uses the P2 M Global Theory Unimod Cov mem one iff  7199232902f3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnimodularLatticeFundamentalSetVolume.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnimodularLatticeFundamentalSetVolume.lean#L21-L23

import Mathlib
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_d9.hex_95.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsFundOne
import Definitions.hex_72.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFundIpow
import Definitions.hex_ec.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsSmulMemOfMemSpanFraction
import Definitions.hex_2e.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnimodularLatticeFundamentalSetVolume
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.DegVol
open scoped Pointwise ENNReal Classical nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.UnimodCov
open GlobalTheory.HomCovolume
attribute [local instance] GlobalTheory.HomCovolume.haar_two

theorem P2M_GlobalTheory_UnimodCov_mem_one_iff__7199232902f3 {K : Type} [Field K] [NumberField K] (x : K) :
    x ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) ↔ x ∈ (1 : Submodule (𝓞 K) K) := by sorry

alias «GlobalTheory».«UnimodCov».«mem_one_iff'» := P2M_GlobalTheory_UnimodCov_mem_one_iff__7199232902f3
