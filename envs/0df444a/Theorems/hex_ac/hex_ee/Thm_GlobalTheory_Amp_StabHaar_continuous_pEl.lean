-- Prove2me | Theorems.hex_ac.hex_ee.Thm_GlobalTheory_Amp_StabHaar_continuous_pEl
-- name    : GlobalTheory.Amp.StabHaar.continuous_pEl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:19:08.382168+00:00
-- url     : https://prove2.me/theorems/aceeb8c0-e4cb-52df-97bb-812eb7253e45
-- title:
--   Stab Haar: continuous p El
-- statement:
--   The Stab Haar construction uses the continuous p El property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StabilizerHaarUnimodularNormal.lean#L389-L394
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StabilizerHaarUnimodularNormal.lean#L389-L394

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_57.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommonStabilizerSetEqRangeNormalFormStatement
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_10.hex_74.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LintegralInvEqOfBiInvariantMatGroup
import Definitions.hex_e4.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerHaarUnimodularNormal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.StabHaar
variable {r : ℕ}
variable {k : ℕ}
variable {j : ℕ}

theorem GlobalTheory.Amp.StabHaar.continuous_pEl {X : Type*} [TopologicalSpace X] (f : X → Fin r → Fin (k + 1) → ℂ)
    (g : X → Matrix (Fin r) (Fin r) ℂ) (hf : ∀ a i, Continuous fun q => f q a i) (hg : ∀ a b, Continuous fun q => g q a b)
    (a b : Fin (2 * r + k + 1)) : Continuous fun q => pEl k r (f q) (g q) a b := by sorry
