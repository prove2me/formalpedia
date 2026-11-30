-- Prove2me | Theorems.hex_93.hex_ee.Thm_GlobalTheory_AmpleSpan_InSpan_secScal
-- name    : GlobalTheory.AmpleSpan.InSpan.secScal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:18:45.089714+00:00
-- url     : https://prove2.me/theorems/93ee9a10-573c-4e3c-a996-3282ba47d51e
-- title:
--   In Span: sec Scal
-- statement:
--   The In Span construction uses the sec Scal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/PolarizedAbelianEmbeddingBySections.lean#L504-L526
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/PolarizedAbelianEmbeddingBySections.lean#L504-L526

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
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
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AmpleSpan
open ReciprocityTheory.ChartRestriction.G.H1 ReciprocityTheory.ChartRestriction.G.DVR
variable {X X' Y Y' Z : Scheme.{0}}
variable {L : LB X} {K K' : Type} [Fintype K] [Fintype K'] {φ : K → (Y ⟶ X)} {ε : K → ℤ}
  {φ' : K' → (Y' ⟶ X)} {ε' : K' → ℤ} {h : Y' ⟶ Y}

theorem GlobalTheory.AmpleSpan.InSpan.secScal (hL : L.IsLB) {B B' : Scheme.{0}} {f : Y ⟶ B} {f' : Y' ⟶ B'} {g : B' ⟶ B}
    (w : h ≫ f = f' ≫ g) {ι : Type} [Fintype ι] {t : ι → LB.Sec (LB.LinComb L φ ε)}
    {s : LB.Sec (LB.LinComb L φ ε)} (hs : InSpan f t s) {t' : ι → LB.Sec (LB.LinComb L φ' ε')}
    {s' : LB.Sec (LB.LinComb L φ' ε')} (ht' : ∀ l, GeneratorPullback.SecScal L φ' ε' (t' l) φ ε (t l) h 1)
    (hs' : GeneratorPullback.SecScal L φ' ε' s' φ ε s h 1) : InSpan f' t' s' := by sorry
