-- Prove2me | Theorems.hex_79.hex_52.Thm_GlobalTheory_FunObj_NormUniq_conj_smul_conj_smul
-- name    : GlobalTheory.FunObj.NormUniq.conj_smul_conj_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T23:00:46.757337+00:00
-- url     : https://prove2.me/theorems/79529fdf-5022-5c25-8a33-1142149ba9e0
-- title:
--   Norm Uniq: conj smul conj smul
-- statement:
--   The Norm Uniq construction uses the conj smul conj smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilOperatorFixesConjCosetVector.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilOperatorFixesConjCosetVector.lean#L19-L21

import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_bc.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumUnderAdelicPairModulusOne
import Definitions.hex_c6.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpanRationalTranslatesVacuum
import Definitions.hex_a3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApplyAt0Smul
import Definitions.hex_0e.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilFixesCosetVectorCongruentOneModIdealStatement
import Definitions.hex_79.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridNuUnitTrivial
import Definitions.hex_0c.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CondESupConj
import Definitions.hex_20.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfIdem
import Definitions.hex_2b.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilOperatorFixesConjCosetVector
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField Polynomial
open scoped Pointwise nonZeroDivisors
open Formalism.L2.Host (HChar embTau)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.FunObj GlobalTheory.FunObj.SqNum
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.NormUniq

theorem GlobalTheory.FunObj.NormUniq.conj_smul_conj_smul {D : D7} (I : Ideal (𝓞 D.host.E)) : D.host.conj • D.host.conj • I = I := by sorry
