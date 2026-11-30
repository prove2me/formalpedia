-- Prove2me | Theorems.hex_78.hex_d2.Thm_PositivityTheory_HtPt_Mk_card_char_le
-- name    : PositivityTheory.HtPt.Mk.card_char_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:56:26.401441+00:00
-- url     : https://prove2.me/theorems/78d20f05-b48b-4769-b7b9-152b62e0e18b
-- title:
--   Mk: card char le
-- statement:
--   The Mk construction uses the card char le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/MkWeil.lean#L29-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/MkWeil.lean#L29-L41

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_a5.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenWeil
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_6b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPushEquiv
import Definitions.hex_06.hex_59.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MkWeil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Mk

theorem PositivityTheory.HtPt.Mk.card_char_le (T K : Type) [Group T] [Finite T] [Field K] :
    Finite (T →* Kˣ) ∧ Nat.card (T →* Kˣ) ≤ Nat.card T := by sorry
