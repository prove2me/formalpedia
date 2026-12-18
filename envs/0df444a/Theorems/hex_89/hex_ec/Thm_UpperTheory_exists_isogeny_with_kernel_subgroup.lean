-- Prove2me | Theorems.hex_89.hex_ec.Thm_UpperTheory_exists_isogeny_with_kernel_subgroup
-- name    : UpperTheory.exists_isogeny_with_kernel_subgroup
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T04:39:49.344997+00:00
-- url     : https://prove2.me/theorems/89ec6996-f749-5b90-a32b-9f215b9fdf37
-- title:
--   Upper Theory: exists isogeny with kernel subgroup
-- statement:
--   The Upper Theory construction uses the exists isogeny with kernel subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsIsogenyWithKernelSubgroup.lean#L210-L283
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsIsogenyWithKernelSubgroup.lean#L210-L283

import Definitions.hex_3c.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BiholomorphicLiftSystem
import Definitions.hex_e8.hex_88.Def_Development_AutomorphicArithmetic_SpecialMaps_QuotObjDefs
import Definitions.hex_3d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftSystemRealStructure
import Definitions.hex_a4.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorExistsTypeTjPIsogeny
import Definitions.hex_57.hex_df.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsIsogenyWithKernelSubgroup
import Theorems.hex_92.hex_44.Thm_GlobalTheory_CompHt_PointOver_act
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.ES GlobalTheory.IwLevel UpperTheory.QO
attribute [local instance] ptModuleWvs

theorem UpperTheory.exists_isogeny_with_kernel_subgroup :
    ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (R : Type) [CommRing R] [IsNoetherianRing R] (b : Base D R) (N : ℕ), 3 ≤ N → N.Coprime p → IsUnit ((p : ℕ) : R) → D.m = 1 → ∀ (r : ℤ) (w : Ideal (𝓞 D.F)) (j c : ℕ), w.IsMaximal → uIdeal D r ≤ w → (∃ e : ℕ, c = p ^ e ∧ (0 < j → 0 < e)) → ∀ (k : Type) [Field k] [IsAlgClosed k] (σ : Sp k ⟶ Sp R) (o : Obj b N σ) (H₀ : Subgroup (𝟙_ (Over (Sp k)) ⟶ o.A)), (∀ a : D.O, ∀ h ∈ H₀, h ≫ o.act.act a ∈ H₀) → (∀ h ∈ H₀, KilledBy o w h) → Nat.card H₀ = Ideal.absNorm w ^ j → ∃ (o' : Obj b N σ) (ψ : o.A ⟶ o'.A), IsPIsog c o o' ψ ∧ IsTj r w j o o' ψ ∧ ∀ h : 𝟙_ (Over (Sp k)) ⟶ o.A, (h ≫ ψ = 1 ∧ ∃ e : ℕ, KilledBy o (uIdeal D r ^ e) h) ↔ h ∈ H₀ := by sorry
