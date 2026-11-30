-- Prove2me | Theorems.hex_d0.hex_19.Thm_GlobalTheory_Amp_LocalInputs_decay_low
-- name    : GlobalTheory.Amp.LocalInputs.decay_low
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:18:54.013488+00:00
-- url     : https://prove2.me/theorems/d0196293-5956-5e9b-ad28-124de227cfa5
-- title:
--   Local Inputs: decay low
-- statement:
--   The Local Inputs construction uses the decay low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocInOfUniqOfDecLow.lean#L169-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocInOfUniqOfDecLow.lean#L169-L205

import Mathlib
import Definitions.hex_50.hex_cf.Def_Formalism_HermitianCurvature_BesselNonvanishingReduction
import Definitions.hex_97.hex_af.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DegVand
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_6f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselOneOfUniq
import Definitions.hex_ac.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OpnFrobCompare
import Definitions.hex_df.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocInOfUniqOfDecLow
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.LocalInputs

theorem GlobalTheory.Amp.LocalInputs.decay_low (hD : Formalism.FourierDecayAlt.ThreeDimData.DecLow) {k r : ℕ} (hk : 1 ≤ k) {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {ε : Fin (2 * r + k + 1) → Bool} {lam : Fin (2 * r + k + 1) → ℝ} {σ : Mat k r → (H →L[ℂ] H)}
    (hl : IsHCParam lam) (hσ : IsDSHpk k r ε lam σ) (hg : GapAtLeast ε lam (((2 * r + k + 1 : ℕ) : ℝ) ^ 19))
    {P : Mat k r} (hP : IsCayleyU k r ε P) :
    Decay σ (lowKSub ε lam (fun g => σ (P⁻¹ * g * P))) (2 * ((2 * r + k + 1 : ℕ) : ℝ) ^ 5) := by sorry
