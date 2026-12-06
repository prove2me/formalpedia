-- Prove2me | Theorems.hex_ae.hex_9d.Thm_GlobalTheory_NonzeroFlag_mem_typeSet
-- name    : GlobalTheory.NonzeroFlag.mem_typeSet
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T23:21:26.470075+00:00
-- url     : https://prove2.me/theorems/ae9dc7fd-276d-5826-ac63-5a12dbe27d34
-- title:
--   Nonzero Flag: mem type Set
-- statement:
--   The Nonzero Flag construction uses the mem type Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NonzeroFlagProbabilityBoundOfVolumeRatioInductio.lean#L58-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NonzeroFlagProbabilityBoundOfVolumeRatioInductio.lean#L58-L82

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_84.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalFlagExistsUniqueSemistable
import Definitions.hex_99.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalLatticeFlagIsotropicSelfDualStatement
import Definitions.hex_15.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagExplicitConstantLeExpNegHalfStatement
import Definitions.hex_ab.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagProbabilityBoundOfVolumeRatioStatement
import Definitions.hex_24.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralFlagSizeDensityLeOneStatement
import Definitions.hex_5a.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutInstDegreeRootDiscriminantRankStatement
import Definitions.hex_5e.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumTwoPowPredMulExpNegLeExpNegThirdStatement
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NonzeroFlagProbabilityBoundOfVolumeRatioInductio
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.NonzeroFlag

theorem GlobalTheory.NonzeroFlag.mem_typeSet (I : AutInst) (p q : ℕ) (hs : HasSig I p q) (x : I.GA) (hx : stepLt I x (1 / 2) ≠ ⊥) :
    ∃ J ∈ Finset.Icc 1 q, ∃ c : Composition J, x ∈ typeSet I c.blocksFun (simplexH c.length) := by sorry
