-- Prove2me | Theorems.hex_98.hex_a7.Thm_GlobalTheory_BiextInhab_coeff_laK_of_ne
-- name    : GlobalTheory.BiextInhab.coeff_laK_of_ne
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T09:48:43.819805+00:00
-- url     : https://prove2.me/theorems/98a7d51b-6b50-4cd3-9a49-8ca936e05f6a
-- title:
--   Biext Inhab: coeff la K of ne
-- statement:
--   The Biext Inhab construction uses the coeff la K of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormPowDivFactorialLe.lean#L44-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormPowDivFactorialLe.lean#L44-L49

import Mathlib
import Definitions.hex_e5.hex_9b.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_SolveV
import Definitions.hex_9f.hex_8d.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_EqSingleOfDegreeEqOne
import Definitions.hex_47.hex_83.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Cobdry
import Definitions.hex_b1.hex_12.Def_Formalism_LocalRingCardinality_DataJet
import Definitions.hex_c3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormPowDivFactorialLe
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
variable {K : Type} [Field K] {l d : ℕ}

theorem GlobalTheory.BiextInhab.coeff_laK_of_ne (j : ZMod d) (n : ZMod d →₀ ℕ)
    (h : ∀ e : ℕ, n ≠ Finsupp.single (j - ((2 * e : ℕ) : ZMod d)) (l ^ (2 * e))) :
    coeff n (laK K l d j) = 0 := by sorry
