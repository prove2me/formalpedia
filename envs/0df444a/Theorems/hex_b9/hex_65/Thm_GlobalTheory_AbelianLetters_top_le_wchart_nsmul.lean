-- Prove2me | Theorems.hex_b9.hex_65.Thm_GlobalTheory_AbelianLetters_top_le_wchart_nsmul
-- name    : GlobalTheory.AbelianLetters.top_le_wchart_nsmul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:10:23.629195+00:00
-- url     : https://prove2.me/theorems/b9656e34-1d94-5d8f-8995-f5976a52fec5
-- title:
--   Abelian Letters: top le wchart nsmul
-- statement:
--   The Abelian Letters construction uses the top le wchart nsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/TopLeWchartNsmul.lean#L89-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/TopLeWchartNsmul.lean#L89-L94

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_79.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThickenedPointToTorusExtensionGenerator
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicHomDetermined
import Definitions.hex_d3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TopLeWchartNsmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AbelianLetters
variable [Algebra (FractionRing ℂ) ℂ] {D : Out.DegPre ℂ} {g : ℕ} {ex : (Fin g → ℂ) → Out.GtPtF D ℂ}

theorem GlobalTheory.AbelianLetters.top_le_wchart_nsmul (h : ∀ z z', (ex z).IsAdd (ex z') (ex (z + z'))) {n : ℕ} {b₀ : D.P.A ⟶ D.P.A}
    (hb : b₀ = 𝟙 D.P.A ^ n) (z : Fin g → ℂ) (χ : D.X) (j : Fin 4 → D.P.L.ι) :
    ⊤ ≤ LB.wchart D.P.L (Out.DegPre.gtφ D ℂ (ex ((n : ℂ) • z)).b χ) j ↔
      ⊤ ≤ (show Sp ℂ ⟶ _ from (ex z).b.left) ⁻¹ᵁ LB.wchart D.P.L (Out.DegPre.gtφT D D.P.A b₀ χ) j := by sorry
