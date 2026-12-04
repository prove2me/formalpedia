-- Prove2me | Theorems.hex_68.hex_b2.Thm_GlobalTheory_DefiniteVolume_rank_eq
-- name    : GlobalTheory.DefiniteVolume.rank_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:36:31.976325+00:00
-- url     : https://prove2.me/theorems/68b207e5-4961-5cff-a3e3-bc3758cae308
-- title:
--   Definite Volume: rank eq
-- statement:
--   The Definite Volume construction uses the rank eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryGaugeVolumeLeClassNumberDefinite.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryGaugeVolumeLeClassNumberDefinite.lean#L28-L32

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_bd.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeGaussianSumOfLengthEqTsumStabilizerCosets
import Definitions.hex_2d.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointRationalEquivariance
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Definitions.hex_06.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeStabiliserIsCompactIsOpen
import Definitions.hex_d1.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RiemannianHaarGaugeVolumeUnitaryGroupEqStatement
import Definitions.hex_10.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryGaugeVolumeLeClassNumberDefinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.DefiniteVolume
variable (I : AutInst)

theorem GlobalTheory.DefiniteVolume.rank_eq {r : ℕ} (h : HasSig I r 0) : r = I.n := by sorry
