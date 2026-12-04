-- Prove2me | Theorems.hex_a7.hex_63.Thm_UpperTheory_V_AlgebraTools_jqMult
-- name    : UpperTheory.V.AlgebraTools.jqMult
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:56:19.015689+00:00
-- url     : https://prove2.me/theorems/a763f875-a257-5a3a-baa7-544d411171b3
-- title:
--   Algebra Tools: jq Mult
-- statement:
--   The Algebra Tools construction uses the jq Mult property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/IwJqMult.lean#L326-L333
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/IwJqMult.lean#L326-L333

import Definitions.hex_5a.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HeckePairTop
import Definitions.hex_ff.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TameParahoricRepSplitsAsProduct
import Definitions.hex_b2.hex_4c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwJqMult
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi UpperTheory.V.AlgebraTools GlobalTheory.PRep

theorem UpperTheory.V.AlgebraTools.jqMult :
    GlobalTheory.Published.GeometricLemma → GlobalTheory.Published.BernsteinZelevinskyFiniteness → ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) k) V) (ψ : Fin n → kˣ →* ℂˣ), IsSmooth π → (∀ i, IsSmoothChar (ψ i)) → IsSubquotient π (prinSeries ψ) → FiniteDimensional ℂ (Jacquet π (unipB k (Fin n))) ∧ Module.finrank ℂ (Jacquet π (unipB k (Fin n))) ≤ n.factorial ∧ ∀ μ : (Fin n → kˣ) →* ℂˣ, Module.finrank ℂ (⨅ t, Module.End.maxGenEigenspace (jacB π t) (μ t : ℂ) : Submodule ℂ (Jacquet π (unipB k (Fin n)))) ≤ Nat.card {w : Equiv.Perm (Fin n) // μ = torusChar (ψ ∘ w)} := by sorry
