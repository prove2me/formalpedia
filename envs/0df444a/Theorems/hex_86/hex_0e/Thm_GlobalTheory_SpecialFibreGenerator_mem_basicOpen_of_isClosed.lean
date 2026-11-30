-- Prove2me | Theorems.hex_86.hex_0e.Thm_GlobalTheory_SpecialFibreGenerator_mem_basicOpen_of_isClosed
-- name    : GlobalTheory.SpecialFibreGenerator.mem_basicOpen_of_isClosed
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T07:46:27.113397+00:00
-- url     : https://prove2.me/theorems/860e933e-0c5e-438f-990a-b709c13ee80b
-- title:
--   Special Fibre Generator: mem basic Open of is Closed
-- statement:
--   The Special Fibre Generator construction uses the mem basic Open of is Closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsSecGeneratesSpecialFibre.lean#L58-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsSecGeneratesSpecialFibre.lean#L58-L92

import Mathlib
import Definitions.hex_c2.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingStalkGeneric
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ce.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_OpensRangeChartYSupOpensRangeChartZ
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_13.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSecGeneratesSpecialFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option backward.isDefEq.respectTransparency false
open GlobalTheory
open GlobalTheory.SpecialFibreGenerator
open TopologicalSpace Opposite
variable {X Y : Scheme.{0}}

theorem GlobalTheory.SpecialFibreGenerator.mem_basicOpen_of_isClosed [AlgebraicGeometry.IsIntegral X] {t : Γ(X, ⊤)} {ξ : X}
    (hξ : ∀ x : X, x ∉ X.basicOpen t ↔ ξ ⤳ x)
    (hp : ∀ U : X.Opens, IsAffineOpen U → ξ ∈ U →
      Prime (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op t))
    {L : LB X} (s : L.Sec) {b : L.ι} (hb : ξ ∈ X.basicOpen (s.f b)) {Z : Set X} (hZ : IsClosed Z)
    (hZt : Z ⊆ X.basicOpen t)
    (hs : ∀ y ∈ X.basicOpen t, y ∉ Z → ∃ c, y ∈ X.basicOpen (s.f c))
    {x : X} (hx : x ∉ X.basicOpen t) {a : L.ι} (ha : x ∈ L.U a) : x ∈ X.basicOpen (s.f a) := by sorry
