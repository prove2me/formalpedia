-- Prove2me | Theorems.hex_c4.hex_08.Thm_GlobalTheory_Segre_Embeds_box
-- name    : GlobalTheory.Segre.Embeds.box
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T08:13:36.771441+00:00
-- url     : https://prove2.me/theorems/c40876c8-df6a-4978-9ec3-85ac4008df5f
-- title:
--   Embeds: box
-- statement:
--   The Embeds construction uses the box property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/RelAmpleExternalTensorPowerGroupPower.lean#L147-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/RelAmpleExternalTensorPowerGroupPower.lean#L147-L208

import Mathlib
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_e1.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineAndGeneratedOfWideProduct
import Definitions.hex_91.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RelAmpleExternalTensorPowerGroupPower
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
open GlobalTheory GlobalTheory.Segre
open ReciprocityTheory.ChartRestriction.G.Geo.Tor TopologicalSpace
variable {B Y Y' : Scheme.{0}}
variable {j : ℕ} {P : LB Y} {P' : LB Y'} {ρ : Fin j → (Y' ⟶ Y)} {idx : P'.ι → Fin j → P.ι}

theorem GlobalTheory.Segre.Embeds.box [IsAffine B] {π : Y ⟶ B} {π' : Y' ⟶ B}
    (hw : IsWideProduct π' (fun _ => π) ρ) (hc : ∀ y : Y', ∃ k, y ∈ P'.U k)
    (le : ∀ k i, P'.U k ≤ ρ i ⁻¹ᵁ P.U (idx k i))
    (hg : ∀ (y : Y') k k', y ∈ P'.U k → y ∈ P'.U k' →
      gm (𝟙 Y') y _ (P'.g k k') = ∏ i, gm (ρ i) y _ (P.g (idx k i) (idx k' i)))
    {I : Type} {s : I → LB.Sec P} (h : Embeds π P s) :
    ∃ t : (Fin j → I) → LB.Sec P', Embeds π' P' t := by sorry
