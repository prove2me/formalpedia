-- Prove2me | Theorems.hex_d9.hex_b5.Thm_GlobalTheory_FunObj_NormUniq_cosetVec_mem_TT
-- name    : GlobalTheory.FunObj.NormUniq.cosetVec_mem_TT
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:40:18.928337+00:00
-- url     : https://prove2.me/theorems/d9b5bf6c-17d1-53b1-8adc-c8403a016002
-- title:
--   Norm Uniq: coset Vec mem TT
-- statement:
--   The Norm Uniq construction uses the coset Vec mem TT property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSplitInert.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSplitInert.lean#L25-L27

import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_bc.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumUnderAdelicPairModulusOne
import Definitions.hex_c6.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpanRationalTranslatesVacuum
import Definitions.hex_a3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApplyAt0Smul
import Definitions.hex_89.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OddEigenvectorUniqueUpToUnit
import Definitions.hex_28.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFunctionRationalTranslateMemStatement
import Definitions.hex_85.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetVecMemThetaSpaceStatement
import Definitions.hex_61.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumOverCosetRepresentativesEq
import Definitions.hex_9a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilOperatorFixesCosetVector
import Definitions.hex_2b.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilOperatorFixesConjCosetVector
import Definitions.hex_e8.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitInert
import Theorems.hex_9a.hex_f5.Thm_GlobalTheory_FunObj_CosetTheta_cosetVec_mem_TT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField Polynomial
open scoped Pointwise nonZeroDivisors
open Formalism.L2.Host (HChar embTau)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.FunObj GlobalTheory.FunObj.SqNum
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.NormUniq
variable {D : D7}

theorem GlobalTheory.FunObj.NormUniq.cosetVec_mem_TT {δ t0 : ℂ} {Q : ℕ} (P : Pair D ⊤ δ t0 Q) {𝔪 : Ideal (𝓞 D.host.E)} (h𝔪 : 𝔪 ≠ ⊥) (o : ℕ) :
    cosetVec P 𝔪 o ∈ TT D (tor0 D ⊤ δ) P.a P.d := by sorry
