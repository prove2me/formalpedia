-- Prove2me | Theorems.hex_4b.hex_05.Thm_GlobalTheory_StdReps_localization_conj_le_of_le
-- name    : GlobalTheory.StdReps.localization_conj_le_of_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:48:00.748942+00:00
-- url     : https://prove2.me/theorems/4b05d9ab-a943-556d-80d6-02bba3eeb0ec
-- title:
--   Std Reps: localization conj le of le
-- statement:
--   The Std Reps construction uses the localization conj le of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsUnitaryCarries.lean#L226-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsUnitaryCarries.lean#L226-L239

import Mathlib
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_a3.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_StrongApproximationUnitaryCongruence
import Definitions.hex_d6.hex_73.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_StandardDeterminantUnit
import Definitions.hex_5f.hex_47.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUnitaryCarries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.StdReps
open Formalism.L2.Col Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
variable [StarRing E]

theorem GlobalTheory.StdReps.localization_conj_le_of_le {P : HeightOneSpectrum (𝓞 E)} {N N' : Submodule (𝓞 E) (Sp E n)} (hfg : N.FG)
    (hN : IsUnimodular (hStd E n) N) (hN' : IsUnimodular (hStd E n) N')
    (h : localization₂ P.asIdeal N ≤ localization₂ P.asIdeal N') : localization₂ (conjPrime₂ P).asIdeal N' ≤ localization₂ (conjPrime₂ P).asIdeal N := by sorry
