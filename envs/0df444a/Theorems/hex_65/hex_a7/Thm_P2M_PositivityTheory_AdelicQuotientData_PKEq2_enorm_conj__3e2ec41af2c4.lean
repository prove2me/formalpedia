-- Prove2me | Theorems.hex_65.hex_a7.Thm_P2M_PositivityTheory_AdelicQuotientData_PKEq2_enorm_conj__3e2ec41af2c4
-- name    : P2M_PositivityTheory_AdelicQuotientData_PKEq2_enorm_conj__3e2ec41af2c4
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:26:06.769841+00:00
-- url     : https://prove2.me/theorems/65a7c355-6387-5e15-bf81-abfccba1e07f
-- title:
--   P2 M Positivity Theory Adelic Quotient Data PKEq2 enorm conj  3e2ec41af2c4: P2 M Positivity Theory Adelic Quotient Data PKEq2 enorm conj  3e2ec41af2c4
-- statement:
--   The P2 M Positivity Theory Adelic Quotient Data PKEq2 enorm conj  3e2ec41af2c4 construction uses the P2 M Positivity Theory Adelic Quotient Data PKEq2 enorm conj  3e2ec41af2c4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/KernelEqualitySecondOf.lean#L69-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/KernelEqualitySecondOf.lean#L69-L70

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_09.hex_d1.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_KernelEqualitySecondOf
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.AdelicQuotientData
open PositivityTheory.AdelicQuotientData.PKEq2
variable {E : Type} [Field E] [NumberField E] {k : ℕ}

theorem P2M_PositivityTheory_AdelicQuotientData_PKEq2_enorm_conj__3e2ec41af2c4 (z : ℂ) : ‖conj z‖ₑ = ‖z‖ₑ := by sorry

alias «PositivityTheory».«AdelicQuotientData».«PKEq2».«enorm_conj'» := P2M_PositivityTheory_AdelicQuotientData_PKEq2_enorm_conj__3e2ec41af2c4
