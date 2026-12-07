-- Prove2me | Theorems.hex_70.hex_3b.Thm_GlobalTheory_T_height_comparison_local_green
-- name    : GlobalTheory.T.height_comparison_local_green
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T18:41:52.260738+00:00
-- url     : https://prove2.me/theorems/703b6eff-0a15-504b-aab0-e4078e1a1cb6
-- title:
--   T: height comparison local green
-- statement:
--   The T construction uses the height comparison local green property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightComparisonLocalGreenStatement.lean#L7-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightComparisonLocalGreenStatement.lean#L7-L13

import Mathlib
import Definitions.hex_14.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightComparisonLocalGreen
import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_49.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightComparisonLocalGreenStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier AlgebraicGeometry CategoryTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.height_comparison_local_green : ∀ {F : Type} [Field F] [NumberField F] {C : CxSt F} {Y : Var F} (A : Adl C Y)
    (g : ∀ v : HeightOneSpectrum (𝓞 F), Ext v → AlgPt Y → ℝ) (x : Y.X) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (b : HeightOneSpectrum (𝓞 F) → ℝ) (K : ℝ), 0 ≤ K →
    (∀ v ∉ S, ∀ e y, A.lg v e y = g v e y) → (∀ v e y, |A.lg v e y - g v e y| ≤ b v) →
    ∑ v ∈ S, b v ≤ ((A.n : ℕ) : ℝ) * (Module.finrank ℚ F : ℝ) * K →
    |A.ht x - ({ A with lg := g } : Adl C Y).ht x| ≤ K := by sorry
