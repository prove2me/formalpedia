-- Prove2me | Theorems.hex_94.hex_1d.Thm_GlobalTheory_Amp_StabHaar_DD_pEl
-- name    : GlobalTheory.Amp.StabHaar.DD_pEl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:19:00.263851+00:00
-- url     : https://prove2.me/theorems/941d92a6-3c2b-5e19-bea2-cda5add52f9a
-- title:
--   Stab Haar: DD p El
-- statement:
--   The Stab Haar construction uses the DD p El property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StabilizerDilationWeightsDualIsotropicVector.lean#L449-L507
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StabilizerDilationWeightsDualIsotropicVector.lean#L449-L507

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_57.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommonStabilizerSetEqRangeNormalFormStatement
import Definitions.hex_76.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerHaarUnimodularNormalStatement
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_f1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MatGroupHaarUniqueFiniteCompactOpenPos
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_f3.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerDilationWeightsDualIsotropicVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp Filter Topology
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.StabHaar
variable {k r : ℕ}

theorem GlobalTheory.Amp.StabHaar.DD_pEl {ε : ℝ} (h : ε ≠ 0) (B : Fin r → Fin (k + 1) → ℂ) (S : Matrix (Fin r) (Fin r) ℂ) :
    DD k r ε * pEl k r B S * (DD k r ε)⁻¹ = pEl k r (fun a i => (ε : ℂ) ^ ((r : ℤ) - a.val) * B a i)
      (Matrix.of fun a b => (ε : ℂ) ^ ((r : ℤ) - a.val) * S a b * (ε : ℂ) ^ ((r : ℤ) - b.val)) := by sorry
