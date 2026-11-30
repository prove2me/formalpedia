-- Prove2me | Theorems.hex_5c.hex_ee.Thm_PositivityTheory_HtPt_Mb_LFlatten_Flatten_dominant_minor
-- name    : PositivityTheory.HtPt.Mb.LFlatten.Flatten.dominant_minor
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T23:26:42.356459+00:00
-- url     : https://prove2.me/theorems/5cee65b6-9760-51e9-a81f-1849632d7f1e
-- title:
--   Flatten: dominant minor
-- statement:
--   The Flatten construction uses the dominant minor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/MbLFlatten.lean#L61-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/MbLFlatten.lean#L61-L92

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_f3.hex_a3.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MbLCentre
import Definitions.hex_a4.hex_ac.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_McCramer
import Definitions.hex_43.hex_c5.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MbLPulllocCentre
import Definitions.hex_a6.hex_22.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MaBase
import Definitions.hex_4a.hex_96.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MaSerre
import Definitions.hex_33.hex_f6.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MbLFlatten
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Mb PositivityTheory.HtPt.Mb.LFlatten PositivityTheory.HtPt.Mb.LFlatten.Flatten
variable {Ω : Type} [Field Ω] {E : Type} [AddCommGroup E] [Module Ω E]

theorem PositivityTheory.HtPt.Mb.LFlatten.Flatten.dominant_minor (A : Subring Ω) [IsLocalRing A] (V : Submodule Ω E) {r r' n : ℕ}
    (b₀ : Module.Basis (Fin r) Ω V) (z : Fin n → V) {t : Ω} (ht : t ≠ 0) (b : Fin r' → E)
    (hb : LinearIndependent Ω b) (hV : Submodule.span Ω (Set.range b) = V)
    (hsp : Submodule.span A (Set.range fun k => t • (z k : E)) = Submodule.span A (Set.range b)) :
    ∃ l : Fin r → Fin n, b₀.det (z ∘ l) ≠ 0 ∧ ∀ c : Fin r → Fin n, b₀.det (z ∘ c) / b₀.det (z ∘ l) ∈ A := by sorry
