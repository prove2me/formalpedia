-- Prove2me | Theorems.hex_5e.hex_7c.Thm_GlobalTheory_HatTaylorPlus_ev_monomial
-- name    : GlobalTheory.HatTaylorPlus.ev_monomial
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T05:46:32.328041+00:00
-- url     : https://prove2.me/theorems/5e7c80d1-bd75-453d-93b4-f763ea9f60bf
-- title:
--   Hat Taylor Plus: ev monomial
-- statement:
--   The Hat Taylor Plus construction uses the ev monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/PlusHatsTaylorCoeffLeibnizRule.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/PlusHatsTaylorCoeffLeibnizRule.lean#L19-L20

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_d7.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PlusHatsTaylorCoeffLeibnizRule
import Theorems.hex_ab.hex_70.Thm_Formalism_FourierDecayAlt_P_Mx7_ev_monomial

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

theorem GlobalTheory.HatTaylorPlus.ev_monomial (f : ℕ → A) (n : ℕ) (a : A) : ev f (monomial n a) = f n * a := by sorry
