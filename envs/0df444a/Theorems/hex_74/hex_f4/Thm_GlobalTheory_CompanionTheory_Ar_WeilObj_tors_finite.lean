-- Prove2me | Theorems.hex_74.hex_f4.Thm_GlobalTheory_CompanionTheory_Ar_WeilObj_tors_finite
-- name    : GlobalTheory.CompanionTheory.Ar.WeilObj.tors_finite
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:01:25.364544+00:00
-- url     : https://prove2.me/theorems/74f45b4c-1e71-54fe-99b7-64100cc1af61
-- title:
--   Weil Obj: tors finite
-- statement:
--   The Weil Obj construction uses the tors finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsGenericWeilPairing.lean#L78-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsGenericWeilPairing.lean#L78-L120

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_a5.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenWeil
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_58.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ThetaMove
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_c1.hex_37.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WeilPairingBaseChangeUnitStatement
import Definitions.hex_22.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsGenericWeilPairing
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.WeilObj

theorem GlobalTheory.CompanionTheory.Ar.WeilObj.tors_finite : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (Q : Type)
    [Group Q] (n : ℕ), 0 < n → ∀ ev : D.La → Q, (∀ a c, ev (a + c) = ev a * ev c) → (∀ a, ev (n • a) = 1) →
    (∀ x : Q, x ^ n = 1 → ∃ a, ev a = x) → Finite {x : Q // x ^ n = 1} := by sorry
