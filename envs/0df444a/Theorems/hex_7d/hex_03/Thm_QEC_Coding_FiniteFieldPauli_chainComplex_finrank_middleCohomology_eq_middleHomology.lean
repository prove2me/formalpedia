-- Prove2me | Theorems.hex_7d.hex_03.Thm_QEC_Coding_FiniteFieldPauli_chainComplex_finrank_middleCohomology_eq_middleHomology
-- name    : QEC.Coding.FiniteFieldPauli.chainComplex_finrank_middleCohomology_eq_middleHomology
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T05:49:31.11648+00:00
-- url     : https://prove2.me/theorems/7d039cb8-5c4c-45b8-a07c-d3158b4d3548
-- title:
--   Finite Field Pauli: chain Complex finrank middle Cohomology eq middle Homology
-- statement:
--   Finite chain complexes have equal middle homology and cohomology ranks.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/Stabilizer/FiniteFieldPauli.lean#L1526-L1563
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/Stabilizer/FiniteFieldPauli.lean#L1526-L1563

import Definitions.hex_66.hex_c4.Def_QEC_Coding_Core_Definitions
import Definitions.hex_0c.hex_6e.Def_QEC_Semantics_ErrorCorrection_Detectability
import Definitions.hex_3b.hex_98.Def_QEC_Semantics_ErrorCorrection_FiniteAlphabetLocality
import Definitions.hex_8f.hex_5b.Def_QEC_Semantics_ErrorCorrection_QuditNoInformation
import Definitions.hex_2c.hex_90.Def_QEC_Coding_QLDPC_BPTMeasurementDistance
import Definitions.hex_e1.hex_7e.Def_QEC_Semantics_ErrorCorrection_QuditMatrixElements
import Definitions.hex_99.hex_6c.Def_QEC_Semantics_ErrorCorrection_QuditSubsystem
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.FieldTheory.Finiteness
import Mathlib.NumberTheory.LegendreSymbol.Complex
import Definitions.hex_42.hex_99.Def_QEC_Coding_Stabilizer_FiniteFieldPauli
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.FiniteFieldPauli
open Classical
universe u v
variable {F : Type u} {ι : Type v} [Field F] [Fintype F] [Fintype ι]

theorem QEC.Coding.FiniteFieldPauli.chainComplex_finrank_middleCohomology_eq_middleHomology
    {κ₀ κ₂ : Type v} [Fintype κ₀] [Fintype κ₂]
    (K : ChainComplexData F (Word F κ₀) (Word F ι) (Word F κ₂)) :
    Module.finrank F K.middleCohomology = Module.finrank F K.middleHomology := by sorry
