-- Prove2me | Theorems.hex_c9.hex_e7.Thm_GlobalTheory_HatTaylorPlus_mul_ev
-- name    : GlobalTheory.HatTaylorPlus.mul_ev
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:00:38.021763+00:00
-- url     : https://prove2.me/theorems/c9e79d10-1416-5ac6-a2b7-8ed620def1ce
-- title:
--   Hat Taylor Plus: mul ev
-- statement:
--   The Hat Taylor Plus construction uses the mul ev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/PlusHatsTaylorCoeffLeibnizRule.lean#L40-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/PlusHatsTaylorCoeffLeibnizRule.lean#L40-L41

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_d7.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PlusHatsTaylorCoeffLeibnizRule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HatTaylorPlus
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF Polynomial
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ}
omit [Algebra ℂ A]

theorem GlobalTheory.HatTaylorPlus.mul_ev (z : A) (f : ℕ → A) (P : A[X]) : z * ev f P = ev (fun i => z * f i) P := by sorry
