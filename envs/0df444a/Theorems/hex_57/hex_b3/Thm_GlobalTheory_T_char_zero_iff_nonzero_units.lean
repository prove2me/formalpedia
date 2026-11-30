-- Prove2me | Theorems.hex_57.hex_b3.Thm_GlobalTheory_T_char_zero_iff_nonzero_units
-- name    : GlobalTheory.T.char_zero_iff_nonzero_units
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:11:28.976145+00:00
-- url     : https://prove2.me/theorems/57b37189-8d32-5b33-be9f-2aa36160834e
-- title:
--   T: char zero iff nonzero units
-- statement:
--   The T construction uses the char zero iff nonzero units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CharZeroIffNonzeroUnitsStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CharZeroIffNonzeroUnitsStatement.lean#L10-L11

import Mathlib
import Definitions.hex_33.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CharZeroIffNonzeroUnits
import Mathlib
import Definitions.hex_9b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSncPatchRat
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_17.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CharZeroIffNonzeroUnitsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.char_zero_iff_nonzero_units : ∀ (F : Type) [Field F] [NumberField F] (Ω : Type) [Field Ω] [Algebra (𝓞 F) Ω] (X : Scheme.{0}) (ξ : Sp Ω ⟶ X) (κ : Type) (t : κ → Ω), CoordTie (𝓞 F) ξ t → ∀ p : Cpt ξ, Char0 ξ p ↔ ∀ d : 𝓞 F, d ≠ 0 → unitAt ξ p (algebraMap (𝓞 F) Ω d) := by sorry
