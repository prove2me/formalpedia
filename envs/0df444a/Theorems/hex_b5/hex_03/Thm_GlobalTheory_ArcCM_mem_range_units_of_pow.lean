-- Prove2me | Theorems.hex_b5.hex_03.Thm_GlobalTheory_ArcCM_mem_range_units_of_pow
-- name    : GlobalTheory.ArcCM.mem_range_units_of_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T22:35:41.080203+00:00
-- url     : https://prove2.me/theorems/b503ff7e-8714-5a05-a7bb-19aa058fded2
-- title:
--   Arc CM: mem range units of pow
-- statement:
--   The Arc CM construction uses the mem range units of pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/PsiUnitOnNearOfTauCan.lean#L14-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/PsiUnitOnNearOfTauCan.lean#L14-L23

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_57.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PsiUnitOnOfFixedOverUnramifiedExtension
import Definitions.hex_ed.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PsiUnitOnAbelianLocusUniformisation
import Definitions.hex_5f.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PsiUnitOnNearOfTauCan
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcCM
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.UnramTorsion GlobalTheory.BXOf GlobalTheory.TauTwist

theorem GlobalTheory.ArcCM.mem_range_units_of_pow {W K : Type} [CommRing W] [IsDomain W] [IsIntegrallyClosed W] [Field K] [Algebra W K]
    [IsFractionRing W K] {m : ℕ} (hm : 0 < m) {x : Kˣ}
    (h : x ^ m ∈ (Units.map (algebraMap W K).toMonoidHom).range) : x ∈ (Units.map (algebraMap W K).toMonoidHom).range := by sorry
