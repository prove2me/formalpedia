-- Prove2me | Theorems.hex_d3.hex_2f.Thm_GlobalTheory_OrbDesc_charpoly_conj_sep
-- name    : GlobalTheory.OrbDesc.charpoly_conj_sep
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:46:52.428542+00:00
-- url     : https://prove2.me/theorems/d32f43d3-e2d7-5017-a839-e3199919b465
-- title:
--   Orb Desc: charpoly conj sep
-- statement:
--   The Orb Desc construction uses the charpoly conj sep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwOrbUEqZeroOfCusp.lean#L89-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwOrbUEqZeroOfCusp.lean#L89-L92

import Mathlib
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_ce.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockParOpp
import Definitions.hex_d9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocPartMul
import Definitions.hex_dd.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerSeparableCommutative
import Definitions.hex_ed.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjCentralizerLeBlockDiagonalLeviStatement
import Definitions.hex_d5.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubleCosetVolumeWeightedSumConjStatement
import Definitions.hex_04.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitSumVanishesOfParabolicSums
import Definitions.hex_12.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DsumEqZeroOfFibreSumsStatement
import Definitions.hex_60.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroCentralizerParabolicCosetStabilizeStatement
import Definitions.hex_c1.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumUnipotentConjEqZeroOfConstantTermZeroStatement
import Definitions.hex_ba.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjMemBlockUpperUnipotentRadicalStatement
import Definitions.hex_cb.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwOrbUEqZeroOfCusp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped Classical
open GlobalTheory GlobalTheory.OrbDesc

theorem GlobalTheory.OrbDesc.charpoly_conj_sep {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι] (γ c : GL ι K)
    (h : (γ : Matrix ι ι K).charpoly.Separable) : ((c⁻¹ * γ * c : GL ι K) : Matrix ι ι K).charpoly.Separable := by sorry
