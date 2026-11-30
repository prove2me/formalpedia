-- Prove2me | Theorems.hex_95.hex_21.Thm_GlobalTheory_AmpleSpan_iSup_nonzeroLocus_of_inSpan
-- name    : GlobalTheory.AmpleSpan.iSup_nonzeroLocus_of_inSpan
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:26:08.474521+00:00
-- url     : https://prove2.me/theorems/9521aece-257b-5029-a6a1-af4987c082f2
-- title:
--   Ample Span: i Sup nonzero Locus of in Span
-- statement:
--   The Ample Span construction uses the i Sup nonzero Locus of in Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/PolarizedAbelianEmbeddingBySections.lean#L381-L393
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/PolarizedAbelianEmbeddingBySections.lean#L381-L393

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

theorem GlobalTheory.AmpleSpan.iSup_nonzeroLocus_of_inSpan {f : X ⟶ Y} {H : LB X} {ι κ : Type} [Fintype ι]
    {s : κ → LB.Sec H} (hcov : ⨆ j, nonzeroLocus (s j) = ⊤) {t : ι → LB.Sec H}
    (hst : ∀ j, InSpan f t (s j)) : ⨆ l, nonzeroLocus (t l) = ⊤ := by sorry
