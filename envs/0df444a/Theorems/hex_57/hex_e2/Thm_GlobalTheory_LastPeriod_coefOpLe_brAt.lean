-- Prove2me | Theorems.hex_57.hex_e2.Thm_GlobalTheory_LastPeriod_coefOpLe_brAt
-- name    : GlobalTheory.LastPeriod.coefOpLe_brAt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T03:25:59.058831+00:00
-- url     : https://prove2.me/theorems/57e27c19-f09d-502f-8104-04969bb9f63c
-- title:
--   Last Period: coef Op Le br At
-- statement:
--   The Last Period construction uses the coef Op Le br At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodBoundLastLog.lean#L26-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodBoundLastLog.lean#L26-L43

import Mathlib
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
import Definitions.hex_fd.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeightedNormSquareRows
import Definitions.hex_cb.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_OrthogonalNormSquareSum
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_bf.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefficientGramPosSemidefAndNormAtPlace
import Definitions.hex_20.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetOperatorBoundAtEmbeddingOfComplexOpNormSq
import Definitions.hex_f7.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodBoundLastLog
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColRows
open scoped ComplexOrder Matrix
noncomputable section
open GlobalTheory GlobalTheory.LastPeriod
open GlobalTheory.IndefiniteRowSideFullHecke.OrthogonalNormSquareSum GlobalTheory.ColNorms GlobalTheory.PeriodClassSum

theorem GlobalTheory.LastPeriod.coefOpLe_brAt (hL : LastMapNorm) {K : Type} [Field K] [CharZero K] [StarRing K] (σ : K →+* ℂ) {ι : Type} [Fintype ι]
    {N n : ℕ} (hN : N = n + 1) (lam : ι → DomWeight N) (sg : ι → DomWeight n)
    (hI : ∀ τ, Br.Interlace hN (lam τ) (sg τ)) (hS : ∀ τ, Br.SameShift (lam τ) (sg τ)) (T : ℝ) (hT : 0 < T) (t : ι → K)
    (ht : ∀ τ, star (σ (t τ)) * σ (t τ) = (T : ℂ)) :
    CoefOpLe σ lam sg (Br.brAt hN lam sg t) (T ^ (-∑ τ, Br.nBr (lam τ) (sg τ)) * orthNormSq hN lam sg) := by sorry
