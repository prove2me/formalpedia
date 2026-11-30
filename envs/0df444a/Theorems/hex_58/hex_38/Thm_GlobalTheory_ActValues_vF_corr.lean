-- Prove2me | Theorems.hex_58.hex_38.Thm_GlobalTheory_ActValues_vF_corr
-- name    : GlobalTheory.ActValues.vF_corr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:09:55.147231+00:00
-- url     : https://prove2.me/theorems/5838707e-befc-5789-91dc-415a1e4623c8
-- title:
--   Act Values: v F corr
-- statement:
--   The Act Values construction uses the v F corr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/VFCorr.lean#L18-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/VFCorr.lean#L18-L25

import Mathlib
import Definitions.hex_8e.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ReframeSt
import Definitions.hex_8e.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIntegralDegenerationValues
import Definitions.hex_38.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_VFCorr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.Arch
open GlobalTheory GlobalTheory.ActValues
open GlobalTheory.TorusExt GlobalTheory.ValuesExist
variable {F : Type} [Field F] {X Y Y' : Scheme.{0}} {L : LB X} {K K' K'' : Type} [Fintype K] [Fintype K'] [Fintype K'']
  {J : (Sp F ⟶ X) → L.ι}

theorem GlobalTheory.ActValues.vF_corr {z : Sp F} (hJ : Good L z J) {φ : K → (Y' ⟶ X)} {ε : K → ℤ} {φ' : K' → (Y ⟶ X)} {ε' : K' → ℤ}
    {φ'' : K'' → (Y' ⟶ X)} {ε'' : K'' → ℤ} {t : LB.Gen (LB.LinComb L φ ε)} {u : LB.Gen (LB.LinComb L φ' ε')}
    {t' : LB.Gen (LB.LinComb L φ'' ε'')} {h : Y' ⟶ Y}
    (H : LB.Gen.Corr L _ _ _ _ (LB.mulGen L _ _ _ _ t (LB.pullGen L _ _ u h)) t') (r : Sp F ⟶ Y') :
    vF t r J * vF u (r ≫ h) J = vF t' r J := by sorry
