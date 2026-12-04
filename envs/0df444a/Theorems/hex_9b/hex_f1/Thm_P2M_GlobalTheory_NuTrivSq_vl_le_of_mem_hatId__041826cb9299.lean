-- Prove2me | Theorems.hex_9b.hex_f1.Thm_P2M_GlobalTheory_NuTrivSq_vl_le_of_mem_hatId__041826cb9299
-- name    : P2M_GlobalTheory_NuTrivSq_vl_le_of_mem_hatId__041826cb9299
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T14:41:10.152976+00:00
-- url     : https://prove2.me/theorems/9bf1aea8-09e0-5bca-bc77-9cbbaa62ed72
-- title:
--   P2 M Global Theory Nu Triv Sq vl le of mem hat Id  041826cb9299: P2 M Global Theory Nu Triv Sq vl le of mem hat Id  041826cb9299
-- statement:
--   The P2 M Global Theory Nu Triv Sq vl le of mem hat Id  041826cb9299 construction uses the P2 M Global Theory Nu Triv Sq vl le of mem hat Id  041826cb9299 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VlLeOfMemHatId.lean#L20-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VlLeOfMemHatId.lean#L20-L31

import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_bc.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumUnderAdelicPairModulusOne
import Definitions.hex_c6.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpanRationalTranslatesVacuum
import Definitions.hex_a3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApplyAt0Smul
import Definitions.hex_28.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFunctionRationalTranslateMemStatement
import Definitions.hex_96.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMovesOfSelfDual
import Definitions.hex_c8.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VlLeOfMemHatId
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
noncomputable section
open GlobalTheory GlobalTheory.NuTrivSq
variable {D : D7}
open GlobalTheory.Mem.Col2.SplitChar

theorem P2M_GlobalTheory_NuTrivSq_vl_le_of_mem_hatId__041826cb9299 {I : Ideal (𝓞 D.host.E)} {PP : HeightOneSpectrum (𝓞 D.host.E)} {n : ℕ}
    (hI : I ≤ PP.asIdeal ^ n) {x : AE D} (hx : x ∈ hatId D I) : vl D PP x ≤ WithZero.exp (-(n : ℤ)) := by sorry

alias «GlobalTheory».«NuTrivSq».«vl_le_of_mem_hatId'» := P2M_GlobalTheory_NuTrivSq_vl_le_of_mem_hatId__041826cb9299
