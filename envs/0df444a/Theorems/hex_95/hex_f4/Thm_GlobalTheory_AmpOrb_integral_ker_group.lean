-- Prove2me | Theorems.hex_95.hex_f4.Thm_GlobalTheory_AmpOrb_integral_ker_group
-- name    : GlobalTheory.AmpOrb.integral_ker_group
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:16:53.710799+00:00
-- url     : https://prove2.me/theorems/95f4f025-c9b5-51fb-8e77-490d7af4b637
-- title:
--   Amp Orb: integral ker group
-- statement:
--   The Amp Orb construction uses the integral ker group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AmplifierOfHypotheses.lean#L363-L391
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AmplifierOfHypotheses.lean#L363-L391

import Mathlib
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_7f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CellDataSupport
import Definitions.hex_0c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HaarEqSmul
import Definitions.hex_7c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DiscreteSeriesUnitarySmoothBasic
import Definitions.hex_e2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsHaarOnIffGroupsUnitaryUnipotent
import Definitions.hex_f3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GrowthUnitaryGroupRpowNegIntegrable
import Definitions.hex_67.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselCharacterUnipotentRadicalProperties
import Definitions.hex_70.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentRadicalInterConjugateClosedUnimodular
import Definitions.hex_34.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumNormSqEqTrace
import Definitions.hex_e3.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplifierOfHypotheses
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport GlobalTheory.CellAmp Formalism.BasicNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.AmpOrb
variable {k r : ℕ}
open GlobalTheory.CellOrbInt

theorem GlobalTheory.AmpOrb.integral_ker_group (L : LocBessel k r) {γ : MatKR k r} (hγ : γ ∈ UH (Hpk k r))
    (hmul : ∀ g ∈ UH (Hpk k r), ∀ h ∈ UH (Hpk k r), ∀ v, L.σ (g * h) v = L.σ g (L.σ h v))
    (hone : ∀ v, L.σ 1 v = v)
    (huni : ∀ g ∈ UH (Hpk k r), ∀ v w, ⟪L.σ g v, L.σ g w⟫_ℂ = ⟪v, w⟫_ℂ)
    {μG : Measure (Mt k r)} (hμ : ∀ᵐ x ∂μG, Matrix.of x ∈ UH (Hpk k r)) {w : L.Hs} {d : ℂ}
    (hS : ∀ y y' : L.Hs, ∫ x, ⟪y, L.σ (Matrix.of x) w⟫_ℂ * star ⟪y', L.σ (Matrix.of x) w⟫_ℂ ∂μG = d * ⟪y, y'⟫_ℂ)
    (v v' : L.Hs) (ξ : L.Wp) (ξ' : L.Wq) {p : PairSp k r} (hp : p ∈ pairSet L) :
    ∫ x, ker L γ w v v' ξ ξ' (p, x) ∂μG = d • besselIntg L (coefF L v v' ξ ξ') γ p := by sorry
