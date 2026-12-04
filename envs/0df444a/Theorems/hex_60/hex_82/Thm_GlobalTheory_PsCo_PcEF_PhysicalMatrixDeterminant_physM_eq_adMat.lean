-- Prove2me | Theorems.hex_60.hex_82.Thm_GlobalTheory_PsCo_PcEF_PhysicalMatrixDeterminant_physM_eq_adMat
-- name    : GlobalTheory.PsCo.PcEF.PhysicalMatrixDeterminant.physM_eq_adMat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:22:27.21852+00:00
-- url     : https://prove2.me/theorems/6082514f-a32b-5b1e-8cc1-1368a4bfb819
-- title:
--   Physical Matrix Determinant: phys M eq ad Mat
-- statement:
--   The Physical Matrix Determinant construction uses the phys M eq ad Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjointDetTraceClassFunction.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjointDetTraceClassFunction.lean#L21-L23

import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_2c.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VdmSplit
import Definitions.hex_ab.hex_ca.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AdMatConjTranspose
import Definitions.hex_de.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointDetTraceClassFunction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PsCo.PcEG
noncomputable section
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap Matrix
open Formalism.REAL (KG toMK)
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcEF GlobalTheory.PsCo.PcEF.PhysicalMatrixDeterminant
variable {n : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.PsCo.PcEF.PhysicalMatrixDeterminant.physM_eq_adMat (k : Matrix (Fin n) (Fin n) ℂ) (x y : {x : Fin n × Fin n // IsPhys ε x}) :
    physM ε k x y = adMat ε k x.1 y.1 := by sorry
