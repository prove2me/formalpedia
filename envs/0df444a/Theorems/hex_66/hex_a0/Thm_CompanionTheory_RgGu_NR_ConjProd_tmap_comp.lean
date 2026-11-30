-- Prove2me | Theorems.hex_66.hex_a0.Thm_CompanionTheory_RgGu_NR_ConjProd_tmap_comp
-- name    : CompanionTheory.RgGu.NR.ConjProd.tmap_comp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:36:53.882209+00:00
-- url     : https://prove2.me/theorems/66a0cb27-2be3-5f29-9c0c-b922bf9cb811
-- title:
--   Conj Prod: tmap comp
-- statement:
--   The Conj Prod construction uses the tmap comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/GeneralUnitaryRepresentations/ArchimedeanJacquetSegments/ConjProd.lean#L73-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/GeneralUnitaryRepresentations/ArchimedeanJacquetSegments/ConjProd.lean#L73-L79

import Definitions.hex_fd.hex_c4.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_Complementary
import Definitions.hex_2e.hex_1f.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_ConjProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil
open scoped TensorProduct
open CompanionTheory CompanionTheory.RgGu CompanionTheory.RgGu.NR CompanionTheory.RgGu.NR.ConjProd
variable {α : Type} [Fintype α] {X Y : α → Type} [∀ a, AddCommGroup (X a)] [∀ a, Module ℂ (X a)]
  [∀ a, AddCommGroup (Y a)] [∀ a, Module ℂ (Y a)]

theorem CompanionTheory.RgGu.NR.ConjProd.tmap_comp (φ : ∀ a, X a →ₛₗ[starRingEnd ℂ] Y a) (ψ : ∀ a, Y a →ₛₗ[starRingEnd ℂ] X a)
    (h : ∀ a (x : X a), ψ a (φ a x) = x) (t : ⨂[ℂ] a, X a) : tmap ψ (tmap φ t) = t := by sorry
