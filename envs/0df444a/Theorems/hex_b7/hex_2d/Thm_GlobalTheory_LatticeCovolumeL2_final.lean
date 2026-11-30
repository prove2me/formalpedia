-- Prove2me | Theorems.hex_b7.hex_2d.Thm_GlobalTheory_LatticeCovolumeL2_final
-- name    : GlobalTheory.LatticeCovolumeL2.final
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:28:04.084631+00:00
-- url     : https://prove2.me/theorems/b72d9b8d-c6d6-5e5f-bab0-cf8ac1d3f870
-- title:
--   Lattice Covolume L2: final
-- statement:
--   The Lattice Covolume L2 construction uses the final property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/HermFormSumSmul.lean#L181-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/HermFormSumSmul.lean#L181-L196

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajPos
import Definitions.hex_79.hex_4b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainExtension_UnipotentMoves_HermLinApply
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RiemannFormFramePeriodsEqMajorantStatement
import Definitions.hex_15.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsLineBasis
import Definitions.hex_d4.hex_09.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HermFormSumSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries
open GlobalTheory GlobalTheory.LatticeCovolumeL2

theorem GlobalTheory.LatticeCovolumeL2.final {g s : ℕ} (hs : s ≤ g) {dY dO D : ℝ} (hY : 0 < dY) (hD : 0 < D) {ι : Type} [Fintype ι] (u : ι → ℝ)
    (hu : ∀ i, 0 < u i) (h : dO = D * (∏ i, (u i / 2)) ^ 2 * dY) :
    (Real.sqrt (2 ^ g * dY))⁻¹ = (Real.sqrt (2 ^ (g - s) * dO))⁻¹ *
      (Real.sqrt D * ((Real.sqrt (2 ^ s))⁻¹ * ∏ _i : ι, (2 : ℝ)⁻¹)) * ∏ i, u i := by sorry
