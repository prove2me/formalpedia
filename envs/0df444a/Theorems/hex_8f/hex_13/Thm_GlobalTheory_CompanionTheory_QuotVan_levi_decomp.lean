-- Prove2me | Theorems.hex_8f.hex_13.Thm_GlobalTheory_CompanionTheory_QuotVan_levi_decomp
-- name    : GlobalTheory.CompanionTheory.QuotVan.levi_decomp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:43:12.323134+00:00
-- url     : https://prove2.me/theorems/8f132fc5-b1ac-54b1-9ecf-66654b437204
-- title:
--   Quot Van: levi decomp
-- statement:
--   The Quot Van construction uses the levi decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsMulRightInvariantOfCenter.lean#L336-L405
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsMulRightInvariantOfCenter.lean#L336-L405

import Mathlib
import Definitions.hex_0f.hex_5a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_QuotVanish
import Definitions.hex_a1.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralEqSmulIntegralAvg
import Definitions.hex_f2.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsIsometryFlagOfEquiv
import Definitions.hex_fc.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwCentPreservesFlag
import Definitions.hex_f5.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfCommuteOfSeparable
import Definitions.hex_a2.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableNilrad
import Definitions.hex_7b.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_KillingFormDiffCartanInvolution
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_e9.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMulRightInvariantOfCenter
import Theorems.hex_f8.hex_3b.Thm_GlobalTheory_CompanionTheory_NilChangeVar_eq_zero_of_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4 PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QuotVan
variable {n : ℕ}
local notation "Mx" => Matrix (Fin n) (Fin n) ℂ
local notation "Sb" => Submodule ℂ (Fin n → ℂ)
open GlobalTheory.CompanionTheory.NilChangeVar (eq_zero_of_mulVec)

theorem GlobalTheory.CompanionTheory.QuotVan.levi_decomp {W₁ W₂ V₂ V₃ : Sb} (c₁ : W₁ ⊔ V₂ = W₂) (d₁ : W₁ ⊓ V₂ = ⊥) (c₂ : W₂ ⊔ V₃ = ⊤)
    (d₂ : W₂ ⊓ V₃ = ⊥) (q : GL (Fin n) ℂ) (hq₁ : img q W₁ = W₁) (hq₂ : img q W₂ = W₂) :
    ∃ u m : GL (Fin n) ℂ, q = u * m ∧ u.val - 1 ∈ nilrad W₁ W₂ ∧ img m W₁ = W₁ ∧ img m W₂ = W₂ ∧
      img m V₂ = V₂ ∧ img m V₃ = V₃ := by sorry
