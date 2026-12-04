-- Prove2me | Theorems.hex_a8.hex_01.Thm_GlobalTheory_WeylLatDualProof_fockQRight_apply
-- name    : GlobalTheory.WeylLatDualProof.fockQRight_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:53:29.093528+00:00
-- url     : https://prove2.me/theorems/a801f252-3c22-5004-b048-2b5b2e182889
-- title:
--   Weyl Lat Dual Proof: fock QRight apply
-- statement:
--   The Weyl Lat Dual Proof construction uses the fock QRight apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DualBasesColProd.lean#L20-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DualBasesColProd.lean#L20-L20

import Mathlib
import Definitions.hex_bc.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncreasingRowChoicePerColumn
import Definitions.hex_44.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DualBasesColProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.WeylLatDualProof

theorem GlobalTheory.WeylLatDualProof.fockQRight_apply {σ : Type} (f g : MvPolynomial σ ℚ) : fockQRight f g = Formalism.GradedWeylDivisibility.fockQ f g := by sorry
