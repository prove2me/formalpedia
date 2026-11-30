-- Prove2me | Theorems.hex_62.hex_88.Thm_GlobalTheory_BiextInhab_integral_of_funEq
-- name    : GlobalTheory.BiextInhab.integral_of_funEq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:33:31.427165+00:00
-- url     : https://prove2.me/theorems/6288902c-15b0-5f0c-a0dc-fe190621ae25
-- title:
--   Biext Inhab: integral of fun Eq
-- statement:
--   The Biext Inhab construction uses the integral of fun Eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormPowDivFactorialLe.lean#L283-L348
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormPowDivFactorialLe.lean#L283-L348

import Mathlib
import Definitions.hex_e5.hex_9b.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_SolveV
import Definitions.hex_9f.hex_8d.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_EqSingleOfDegreeEqOne
import Definitions.hex_47.hex_83.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Cobdry
import Definitions.hex_b1.hex_12.Def_Formalism_LocalRingCardinality_DataJet
import Definitions.hex_c3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormPowDivFactorialLe
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BiextInhab
open MvPowerSeries Formalism.FG.SolveVAux
open Formalism.G
variable {l : ℕ} [hl : Fact l.Prime] {d : ℕ} {τ : Type}
variable [NeZero d]

theorem GlobalTheory.BiextInhab.integral_of_funEq {T : ZMod d → MvPowerSeries τ ℚ_[l]} (hT0 : ∀ i, constantCoeff (T i) = 0)
    (hT : ∀ j, IntegralMv (subst T (laK ℚ_[l] l d j) -
      (l : ℚ_[l])⁻¹ • expand (l ^ 2) (pow_ne_zero 2 hl.out.ne_zero) (subst T (laK ℚ_[l] l d (j - 2))))) (j : ZMod d) :
    IntegralMv (T j) := by sorry
