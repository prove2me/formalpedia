-- Prove2me | Theorems.hex_a5.hex_c5.Thm_GlobalTheory_TriangularFrames_exists_isCohSub_deg_eq_sum
-- name    : GlobalTheory.TriangularFrames.exists_isCohSub_deg_eq_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:10:47.76377+00:00
-- url     : https://prove2.me/theorems/a5c55ec1-f5a5-5792-86df-6f3257166c4f
-- title:
--   Triangular Frames: exists is Coh Sub deg eq sum
-- statement:
--   The Triangular Frames construction uses the exists is Coh Sub deg eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsCohSubDegEqSum.lean#L460-L514
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsCohSubDegEqSum.lean#L460-L514

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_fa.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsCohSubDegEqSum
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.VB
open GlobalTheory.LB (resG_resG resG_self homOfLinear toMod fun_ext_of_cover)
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM)
open GlobalTheory GlobalTheory.TriangularFrames

theorem GlobalTheory.TriangularFrames.exists_isCohSub_deg_eq_sum (k : Type) [Field k] (C : Scheme.{0}) [Algebra k Γ(C, ⊤)]
    [IsIntegral C] (hC : IsProjCurve k C) (F : C.Modules) (J : Type) (T : J → C.Opens)
    (hT : ⨆ j, T j = ⊤) (κ : J → Type) [∀ j, Fintype (κ j)] (v : ∀ j, κ j → Γ(F, T j))
    (hv : ∀ j, IsFrame (v j)) (α : Type) [Fintype α] (rk : α → ℕ) (e : ∀ j, α ↪ κ j)
    (M : α → LB C) (hM : ∀ a, (M a).IsLB) (idx : ∀ a, J → (M a).ι)
    (hle : ∀ a j, T j ≤ (M a).U (idx a j))
    (H : ∀ j j' a, ∃ cf : α → Γ(C, T j ⊓ T j'),
      cf a = resG C (inf_le_inf (hle a j) (hle a j')) ((M a).g (idx a j) (idx a j')).val ∧
      (∀ b, b ≠ a → rk a ≤ rk b → cf b = 0) ∧
      GlobalTheory.Twist.resM F inf_le_right (v j' (e j' a)) =
        ∑ b, cf b • GlobalTheory.Twist.resM F inf_le_left (v j (e j b)))
    (S : Finset α) (hS : ∀ a ∈ S, ∀ b, rk b < rk a → b ∈ S) :
    ∃ (G : C.Modules) (i : G ⟶ F), IsCohSub i ∧ deg k G = ∑ a ∈ S, degLB k (M a) ∧
      ∀ (j : J) (V : C.Opens) (h : V ≤ T j) (x : Γ(F, V)), (∃ y, i.app V y = x) ↔
        x ∈ Submodule.span Γ(C, V) ((fun a => GlobalTheory.Twist.resM F h (v j (e j a))) '' (S : Set α)) := by sorry
