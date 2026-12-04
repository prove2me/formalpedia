-- Prove2me | Theorems.hex_7a.hex_5c.Thm_GlobalTheory_HatNF_GenPlus_star_ssn
-- name    : GlobalTheory.HatNF.GenPlus.star_ssn
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:11:47.312091+00:00
-- url     : https://prove2.me/theorems/7a5c7180-9c95-5f76-931a-c7d83f0e7757
-- title:
--   Gen Plus: star ssn
-- statement:
--   The Gen Plus construction uses the star ssn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/PlusHatsPassGenerators.lean#L87-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/PlusHatsPassGenerators.lean#L87-L102

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_6c.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsAdmissibleSplittingCharPairMulTwist
import Definitions.hex_cc.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PlusHatsPassGenerators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.GenPlus
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open Formalism.FourierDecayAlt.P.MAx3.H
noncomputable section
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]
variable {P : M.Par} {d : Q.NFData P A}
variable [StarModule ℂ A]
omit [StarModule ℂ A]

theorem GlobalTheory.HatNF.GenPlus.star_ssn (h : HatHyp d) (l : ℕ) : star (ssn d l) = star (d.SS l) * (d.L.Dr * d.L.Drbi) := by sorry
