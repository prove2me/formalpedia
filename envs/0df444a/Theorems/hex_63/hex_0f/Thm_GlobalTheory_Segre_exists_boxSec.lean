-- Prove2me | Theorems.hex_63.hex_0f.Thm_GlobalTheory_Segre_exists_boxSec
-- name    : GlobalTheory.Segre.exists_boxSec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:11:22.32657+00:00
-- url     : https://prove2.me/theorems/630fc232-f510-5a61-81f7-21f6730977e4
-- title:
--   Segre: exists box Sec
-- statement:
--   The Segre construction uses the exists box Sec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/RelAmpleExternalTensorPowerGroupPower.lean#L131-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/RelAmpleExternalTensorPowerGroupPower.lean#L131-L145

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

theorem GlobalTheory.Segre.exists_boxSec (le : ∀ k i, P'.U k ≤ ρ i ⁻¹ᵁ P.U (idx k i))
    (hg : ∀ (y : Y') k k', y ∈ P'.U k → y ∈ P'.U k' →
      gm (𝟙 Y') y _ (P'.g k k') = ∏ i, gm (ρ i) y _ (P.g (idx k i) (idx k' i)))
    (s : Fin j → LB.Sec P) : ∃ t : LB.Sec P', ∀ k (y : Y'), y ∈ P'.U k →
      gs (𝟙 Y') y _ (t.f k) = ∏ i, gs (ρ i) y _ ((s i).f (idx k i)) := by sorry
