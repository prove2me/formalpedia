-- Prove2me | Theorems.hex_67.hex_8a.Thm_GlobalTheory_AmpOrb_ker_act
-- name    : GlobalTheory.AmpOrb.ker_act
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:51:06.053899+00:00
-- url     : https://prove2.me/theorems/678a43f7-b8fa-5b3d-8ad0-92ded0a5261f
-- title:
--   Amp Orb: ker act
-- statement:
--   The Amp Orb construction uses the ker act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AmplifierOfHypotheses.lean#L306-L330
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AmplifierOfHypotheses.lean#L306-L330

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

theorem GlobalTheory.AmpOrb.ker_act (L : LocBessel k r) {γ : MatKR k r} (hγ : γ ∈ UH (Hpk k r)) (hrel : IsRelStab L γ)
    (w v v' : L.Hs) (ξ : L.Wp) (ξ' : L.Wq) {a : MatKR k r} (ha : a ∈ RStab k r γ) {p : PairSp k r}
    (hp : p ∈ pairSet L) (x : Mt k r) :
    ker L γ w v v' ξ ξ' (stabAct γ a p, x) =
      ker L γ w v v' ξ ξ' (p, Matrix.of.symm (γ⁻¹ * a⁻¹ * γ * Matrix.of x)) := by sorry
