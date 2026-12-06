-- Prove2me | Theorems.hex_87.hex_f0.Thm_P2M_Formalism_IndefR_Fin_facts_at_e__4562ef9b9ae2
-- name    : P2M_Formalism_IndefR_Fin_facts_at_e__4562ef9b9ae2
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T19:13:41.838968+00:00
-- url     : https://prove2.me/theorems/87f05397-90ad-5958-9230-51d489a23a3c
-- title:
--   P2 M Formalism Indef R Fin facts at e  4562ef9b9ae2: P2 M Formalism Indef R Fin facts at e  4562ef9b9ae2
-- statement:
--   The P2 M Formalism Indef R Fin facts at e  4562ef9b9ae2 construction uses the P2 M Formalism Indef R Fin facts at e  4562ef9b9ae2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/SplitLin.lean#L18-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/SplitLin.lean#L18-L69

import Definitions.hex_68.hex_ae.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SplitLem
import Definitions.hex_43.hex_0d.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceFinal
import Definitions.hex_c4.hex_a9.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SplitLin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1600000
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix MeasureTheory NumberField
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem P2M_Formalism_IndefR_Fin_facts_at_e__4562ef9b9ae2 (hPD : PlaceLatDual D) {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1)) (S T : HSp D)
    {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
    (hS : IsSelfDualC S ΛS) (hT : IsSelfDualC T ΛT) {P : Finset (Formalism.L2.DIV.Pl D.host.E)} {e e₁ : AE D}
    (he : IsIdemSum e P) (he₁ : IsSplitIdem D e₁) (h1 : e₁ * e = e₁) :
    (∀ u ∈ latAll S T ΛS ΛT, u.map (fun a => e₁ * a) ∈ latAll S T ΛS ΛT) ∧
    (∀ x ∈ latAll S T ΛS ΛT, IsHalf e₁ x → ∀ y ∈ latAll S T ΛS ΛT, IsHalf (cA D e₁) y → ψ (symplO S T x y) = 1) ∧
    (∀ y, IsHalf (cA D e₁) y → (∀ x ∈ latAll S T ΛS ΛT, IsHalf e₁ x → ψ (symplO S T x y) = 1) →
      y ∈ latAll S T ΛS ΛT) ∧
    (∀ x, IsHalf e₁ x → (∀ y ∈ latAll S T ΛS ΛT, IsHalf (cA D e₁) y → ψ (symplO S T x y) = 1) →
      x ∈ latAll S T ΛS ΛT) ∧
    (∀ k : ℕ, 0 < k → ∃ R : Finset (WO S T), ∀ u ∈ latAll S T ΛS ΛT, IsHalf e₁ u →
      ∃ r ∈ R, ∃ v ∈ latAll S T ΛS ΛT, IsHalf e₁ v ∧ u = r + k • v) ∧
    (∀ k : ℕ, 0 < k → ∃ R : Finset (WO S T), ∀ u ∈ latAll S T ΛS ΛT, IsHalf (cA D e₁) u →
      ∃ r ∈ R, ∃ v ∈ latAll S T ΛS ΛT, IsHalf (cA D e₁) v ∧ u = r + k • v) ∧
    (∀ x, IsHalf e₁ x → ∃ k : ℕ, 0 < k ∧ k • x ∈ latAll S T ΛS ΛT) ∧
    (∀ y, IsHalf (cA D e₁) y → ∃ k : ℕ, 0 < k ∧ k • y ∈ latAll S T ΛS ΛT) := by sorry

alias «Formalism».«IndefR».«Fin».«facts_at_e₁» := P2M_Formalism_IndefR_Fin_facts_at_e__4562ef9b9ae2
