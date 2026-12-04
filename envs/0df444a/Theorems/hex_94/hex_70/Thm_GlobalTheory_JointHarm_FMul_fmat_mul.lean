-- Prove2me | Theorems.hex_94.hex_70.Thm_GlobalTheory_JointHarm_FMul_fmat_mul
-- name    : GlobalTheory.JointHarm.FMul.fmat_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T03:10:40.458419+00:00
-- url     : https://prove2.me/theorems/947015b2-2f0f-59d4-bb63-8b3c8ea2d022
-- title:
--   FMul: fmat mul
-- statement:
--   The FMul construction uses the fmat mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FockPolynomialActionOneMulAdjoint.lean#L173-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FockPolynomialActionOneMulAdjoint.lean#L173-L196

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHolRepOfIsTau
import Definitions.hex_6e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialActionOneMulAdjoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.JointHarm GlobalTheory.JointHarm.FMul
open MvPolynomial Matrix Formalism.L2.DIV
variable {m n : ℕ}
variable {ι : Type} [DecidableEq ι]

theorem GlobalTheory.JointHarm.FMul.fmat_mul [Fintype ι] (ε : ι → Fin m → Bool) (k k' : ι → Matrix (Fin m) (Fin m) ℂ)
    (u u' : ι → Matrix (Fin n) (Fin n) ℂ) (hk' : ∀ τ, k' τ ∈ GlobalTheory.Dec.KC (ε τ)) :
    fmat ε (k * k') (u * u') = fmat ε k u * fmat ε k' u' := by sorry
