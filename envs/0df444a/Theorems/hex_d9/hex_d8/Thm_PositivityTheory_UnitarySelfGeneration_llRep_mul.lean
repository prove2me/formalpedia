-- Prove2me | Theorems.hex_d9.hex_d8.Thm_PositivityTheory_UnitarySelfGeneration_llRep_mul
-- name    : PositivityTheory.UnitarySelfGeneration.llRep_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:37:00.48633+00:00
-- url     : https://prove2.me/theorems/d9d803af-4cd3-4baa-b567-10305de6df8f
-- title:
--   Unitary Self Generation: ll Rep mul
-- statement:
--   The Unitary Self Generation construction uses the ll Rep mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/LLineiso.lean#L138-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/LLineiso.lean#L138-L142

import Mathlib
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_eb.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePointStatement
import Definitions.hex_45.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjugateHermitianLineIsometries
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_a4.hex_68.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_LLineiso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp
open PositivityTheory PositivityTheory.UnitarySelfGeneration
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem PositivityTheory.UnitarySelfGeneration.llRep_mul {y : (Σ k, ι k) → Ω} {c : ∀ k, ι k} {s t : Ω} {F G : MRing ι} {α β : K → ℕ}
    (h : LlRep y c s F α) (h' : LlRep y c t G β) : LlRep y c (s * t) (F * G) (α + β) := by sorry
