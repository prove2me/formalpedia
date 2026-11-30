-- Prove2me | Theorems.hex_d0.hex_b5.Thm_GlobalTheory_SecRingIso_PresMul_transfer
-- name    : GlobalTheory.SecRingIso.PresMul.transfer
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:22:11.073778+00:00
-- url     : https://prove2.me/theorems/d0b537b2-336f-4413-8fb4-a63760aa2f0e
-- title:
--   Pres Mul: transfer
-- statement:
--   The Pres Mul construction uses the transfer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsIsoOfSectionRingEquiv.lean#L229-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsIsoOfSectionRingEquiv.lean#L229-L251

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_f6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecExtendOfNonzeroLocus
import Definitions.hex_aa.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRingEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.SecRingIso
open ReciprocityTheory.ChartRestriction.G.Geo.Tor LBGerm TopologicalSpace
variable {X X' Y Z : Scheme.{0}} {L : LB X} {L' : LB X'} {n m k : ℕ}
variable {θ : ∀ n : ℕ, 1 ≤ n → (H0 L' n ≃ H0 L n)}

theorem GlobalTheory.SecRingIso.PresMul.transfer [CompactSpace X] [QuasiSeparatedSpace X] (hL : L.IsLB) (h : PresMul θ) (hn : 1 ≤ n)
    (hk : 1 ≤ k) (s : H0 L' n) (a b : H0 L' k) (e : ∀ (x : X) j, x ∈ nonzeroLocus (θ n hn s) → x ∈ ch L j →
      sv (𝟙 X) x (θ k hk a) j = sv (𝟙 X) x (θ k hk b) j) (x : X') (j : Fin 1 → L'.ι) (hx : x ∈ nonzeroLocus s)
    (hj : x ∈ ch L' j) : sv (𝟙 X') x a j = sv (𝟙 X') x b j := by sorry
