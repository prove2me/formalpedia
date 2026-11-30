-- Prove2me | Theorems.hex_7a.hex_d4.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_RecCyc_defect_mem_B_iff
-- name    : ReciprocityTheory.DiscreteGroups.LocalClassField.RecCyc.defect_mem_B_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:32:01.568846+00:00
-- url     : https://prove2.me/theorems/7ad43fd1-3848-5619-b053-8f247e587460
-- title:
--   Rec Cyc: defect mem B iff
-- statement:
--   The Rec Cyc construction uses the defect mem B iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/RecCyclicB.lean#L45-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/RecCyclicB.lean#L45-L66

import Mathlib
import Definitions.hex_3d.hex_b6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecCyclicA
import Definitions.hex_09.hex_01.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecCyclicB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField ReciprocityTheory.DiscreteGroups.LocalClassField.RecCyc
open _root_.Neutral.B1 ReciprocityTheory.Coh Function

theorem ReciprocityTheory.DiscreteGroups.LocalClassField.RecCyc.defect_mem_B_iff {R : Type} [CommRing R] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (M : TRep R G) [Fintype G] [DiscreteTopology G] {t : G → ℚ} {m : (Fin 2 → G) → ℤ}
    (hm : ∀ g, (m g : ℚ) = t (g 0) + t (g 1) - t (g 0 * g 1)) (a : M.V) (ha : ∀ g, M.rho g a = a)
    (z : M.coch.X 2) (hza : ∀ g, z.1 g = m g • a) (g₀ : G) (hg : ∀ g, g ∈ Subgroup.zpowers g₀)
    (hr : ∀ e : ℕ, (∃ j : ℤ, (e : ℚ) * t g₀ = j) → g₀ ^ e = 1) :
    z ∈ M.coch.B 2 ↔ ∃ y, ∑ g, M.rho g y = a := by sorry
