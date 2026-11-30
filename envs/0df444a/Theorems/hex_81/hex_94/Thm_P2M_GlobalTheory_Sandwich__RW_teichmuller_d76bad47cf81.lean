-- Prove2me | Theorems.hex_81.hex_94.Thm_P2M_GlobalTheory_Sandwich__RW_teichmuller_d76bad47cf81
-- name    : P2M_GlobalTheory_Sandwich__RW_teichmuller_d76bad47cf81
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:05:23.650046+00:00
-- url     : https://prove2.me/theorems/81946a8d-b4f3-4249-b48a-02c85735a89c
-- title:
--   P2 M Global Theory Sandwich  RW teichmuller d76bad47cf81: P2 M Global Theory Sandwich  RW teichmuller d76bad47cf81
-- statement:
--   The P2 M Global Theory Sandwich  RW teichmuller d76bad47cf81 construction uses the P2 M Global Theory Sandwich  RW teichmuller d76bad47cf81 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachLatticeSandwichAinf.lean#L247-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachLatticeSandwichAinf.lean#L247-L260

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_13.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusIntegralityTensorAinfCoefficientsStatement
import Definitions.hex_d9.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeSandwichAinf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open TensorProduct Module
noncomputable section
open GlobalTheory GlobalTheory.Sandwich

theorem P2M_GlobalTheory_Sandwich__RW_teichmuller_d76bad47cf81 {l : ℕ} [Fact l.Prime] (LL : FinExt l) (e : OCb l) :
    φRW LL (inclR LL (1 + (1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] (WittVector.teichmuller l e - 1))) =
      inclR LL (1 + (1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] (WittVector.teichmuller l e - 1)) ^ l := by sorry

alias «GlobalTheory».«Sandwich».«φRW_teichmuller» := P2M_GlobalTheory_Sandwich__RW_teichmuller_d76bad47cf81
