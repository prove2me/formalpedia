-- Prove2me | Theorems.hex_49.hex_a1.Thm_GlobalTheory_VolMaxK_hs_nonneg
-- name    : GlobalTheory.VolMaxK.hs_nonneg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:51:16.862263+00:00
-- url     : https://prove2.me/theorems/49a182e3-2f21-54cd-a1d6-9e4648d65aa4
-- title:
--   Vol Max K: hs nonneg
-- statement:
--   The Vol Max K construction uses the hs nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/VolumeUnitaryMaximalCompactEqProd.lean#L204-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/VolumeUnitaryMaximalCompactEqProd.lean#L204-L206

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_a7.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TendstoOfSqueeze
import Definitions.hex_45.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RiemannianHaarGaugeExistsPosUnique
import Definitions.hex_2d.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAlgebrasMaxCompactAndLeviInterStatement
import Definitions.hex_83.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RiemannianHaarGaugeWholeGroupStatement
import Definitions.hex_cb.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaugeMeasureMatrixAlgebraSubgroupLocalAsymptoticStatement
import Definitions.hex_d1.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RiemannianHaarGaugeVolumeUnitaryGroupEqStatement
import Definitions.hex_9b.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolumeUnitaryMaximalCompactEqProd
import Theorems.hex_f7.hex_a5.Thm_GlobalTheory_GaugeSubLip_hs_nonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.VolMaxK
open Formalism.REAL hiding volU
open GlobalTheory.GaugeProd
variable {n p q : ℕ}

theorem GlobalTheory.VolMaxK.hs_nonneg (g : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ hs g := by sorry
