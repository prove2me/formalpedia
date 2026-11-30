-- Prove2me | Theorems.hex_d0.hex_1b.Thm_GlobalTheory_BiextInhab_funEq_subst
-- name    : GlobalTheory.BiextInhab.funEq_subst
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:49:05.416244+00:00
-- url     : https://prove2.me/theorems/d01b13a5-c7b5-5d45-847a-cda77ccb778d
-- title:
--   Biext Inhab: fun Eq subst
-- statement:
--   The Biext Inhab construction uses the fun Eq subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormPowDivFactorialLe.lean#L257-L281
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormPowDivFactorialLe.lean#L257-L281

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

theorem GlobalTheory.BiextInhab.funEq_subst {P : ZMod d → MvPowerSeries τ ℚ_[l]} (hP0 : ∀ i, constantCoeff (P i) = 0)
    (hP : ∀ i, IntegralMv (P i)) (j : ZMod d) :
    IntegralMv (subst P (laK ℚ_[l] l d j) -
      (l : ℚ_[l])⁻¹ • expand (l ^ 2) (pow_ne_zero 2 hl.out.ne_zero) (subst P (laK ℚ_[l] l d (j - 2)))) := by sorry
