-- Prove2me | Theorems.hex_91.hex_5a.Thm_GlobalTheory_T_exists_nonzero_invariant_trilinear_form
-- name    : GlobalTheory.T.exists_nonzero_invariant_trilinear_form
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:32:32.001304+00:00
-- url     : https://prove2.me/theorems/915a5eed-7f3a-5ef4-84dc-d18b90132425
-- title:
--   T: exists nonzero invariant trilinear form
-- statement:
--   The T construction uses the exists nonzero invariant trilinear form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNonzeroInvariantTrilinearForm.lean#L111-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNonzeroInvariantTrilinearForm.lean#L111-L190

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMidJacAt
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_f2.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwiningMapIntoInducedRight
import Definitions.hex_23.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedRepresentationIrreducible
import Definitions.hex_b3.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedCharIntertwiningUnif
import Definitions.hex_83.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaIntegralEquivariantNonzero
import Definitions.hex_33.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InductionContragredient
import Definitions.hex_d8.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroInvariantTrilinearForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit
  GlobalTheory.ThK.DetProd GlobalTheory.ThK.MidJac
set_option maxHeartbeats 1600000
open GlobalTheory.TrivPair

theorem GlobalTheory.T.exists_nonzero_invariant_trilinear_form : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (x x' : ℕ), x' ≤ x → ∀ (α β : kˣ →* ℂˣ), GlobalTheory.KSplit.IsSmU α → GlobalTheory.KSplit.IsSmU β →
    ∃ P : GlobalTheory.SplitWeil.SB (Matrix (Fin x') (Fin (x + x')) k) →ₗ[ℂ] GlobalTheory.SmGL.IndSp (GlobalTheory.ThK.MidJac.e2 x x') (GlobalTheory.SmGL.ofChar (GlobalTheory.ThK.DetProd.twoDet x x' α β)) →ₗ[ℂ] ℂ, P ≠ 0 ∧
      ∀ (g : GL (Fin x') k) (h : GL (Fin (x + x')) k) (Ψ Ψ' : GlobalTheory.SplitWeil.SB (Matrix (Fin x') (Fin (x + x')) k)),
        (Ψ' : Matrix (Fin x') (Fin (x + x')) k → ℂ) = GlobalTheory.SplitFlip.omB (α / β)⁻¹ α⁻¹ g h Ψ →
          ∀ u, P Ψ' (GlobalTheory.ThK.MidJac.detInd x x' α β h u) = P Ψ u := by sorry
