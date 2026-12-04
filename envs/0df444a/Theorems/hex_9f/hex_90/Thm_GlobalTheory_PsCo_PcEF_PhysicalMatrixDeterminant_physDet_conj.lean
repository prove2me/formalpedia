-- Prove2me | Theorems.hex_9f.hex_90.Thm_GlobalTheory_PsCo_PcEF_PhysicalMatrixDeterminant_physDet_conj
-- name    : GlobalTheory.PsCo.PcEF.PhysicalMatrixDeterminant.physDet_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:59:13.565661+00:00
-- url     : https://prove2.me/theorems/9f9062b8-3b54-523d-9c24-db5f981ce92f
-- title:
--   Physical Matrix Determinant: phys Det conj
-- statement:
--   The Physical Matrix Determinant construction uses the phys Det conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjointDetTraceClassFunction.lean#L47-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjointDetTraceClassFunction.lean#L47-L60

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

theorem GlobalTheory.PsCo.PcEF.PhysicalMatrixDeterminant.physDet_conj (k k' : KG ε) : physDet ε (toMK (k'⁻¹ * k * k')) = physDet ε (toMK k) := by sorry
