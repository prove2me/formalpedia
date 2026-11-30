-- Prove2me | Theorems.hex_cb.hex_1a.Thm_GlobalTheory_AmpleSpan_embedsBy_powOver_of_inSpan
-- name    : GlobalTheory.AmpleSpan.embedsBy_powOver_of_inSpan
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:25:40.246161+00:00
-- url     : https://prove2.me/theorems/cb1aaefa-adf7-4690-9d5a-0fb1e7a57748
-- title:
--   Ample Span: embeds By pow Over of in Span
-- statement:
--   The Ample Span construction uses the embeds By pow Over of in Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/PolarizedAbelianEmbeddingBySections.lean#L584-L589
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/PolarizedAbelianEmbeddingBySections.lean#L584-L589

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
variable {S : Scheme.{0}} (A : Over S) [GrpObj A] {L : LB A.left} {N : ℕ}

theorem GlobalTheory.AmpleSpan.embedsBy_powOver_of_inSpan [UniversallyClosed A.hom] {U : S.Opens} (hU : IsAffineOpen U)
    {M : ℕ} {s : Fin (M + 1) → LB.Sec (powOver A L U N)} (hs : EmbedsBy (A.hom ∣_ U) s)
    {ι : Type} [Fintype ι] (t : ι → LB.Sec (powOver A L U N))
    (hst : ∀ j, InSpan (A.hom ∣_ U) t (s j)) : EmbedsBy (A.hom ∣_ U) t := by sorry
