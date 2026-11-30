-- Prove2me | Theorems.hex_8c.hex_b3.Thm_UpperTheory_Lit_Mix_bound
-- name    : UpperTheory.Lit.Mix.bound
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:40:24.37535+00:00
-- url     : https://prove2.me/theorems/8cb3659d-5c38-5a49-a6f8-5393ab389f6f
-- title:
--   Mix: bound
-- statement:
--   The Mix construction uses the bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/GeneralLinearGroups/MBound.lean#L131-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/GeneralLinearGroups/MBound.lean#L131-L206

import Mathlib
import Definitions.hex_44.hex_c7.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_CasselmanSuffTemp
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_ff.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsAverage
import Definitions.hex_66.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactOpenSubgroupsBasis
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_cb.hex_8a.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_MBound
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult UpperTheory.Lit.Cas

theorem UpperTheory.Lit.Mix.bound :
    ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (m n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (W₁ : Type) [AddCommGroup W₁] [Module ℂ W₁] (W₂ : Type) [AddCommGroup W₂] [Module ℂ W₂] (σ : Representation ℂ (GL (Fin (m + n)) k) V) (π₁ : Representation ℂ (GL (Fin m) k) W₁) (π₂ : Representation ℂ (GL (Fin n) k) W₂), IsAdmissible σ → Nontrivial V → IsUnitarisable σ → (∃ f : σ.IntertwiningMap (prod₂ π₁ π₂), Function.Injective f) → ∀ (t : kˣ), Tendsto (fun i : ℕ => (t : k) ^ i) atTop (𝓝 0) → ∀ c : ℂ, (∀ v, π₁ (Matrix.GeneralLinearGroup.scalar (Fin m) t) v = c • v) → ‖c * ((absPow k (((m * n : ℕ) : ℂ) / 2) t : ℂˣ) : ℂ)‖ ≤ 1 := by sorry
