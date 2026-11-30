-- Prove2me | Theorems.hex_db.hex_11.Thm_PI_MassDataKppVolLemmas_HelpSng_eval_e_ne
-- name    : PI.MassDataKppVolLemmas.HelpSng_eval_e_ne
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:39:43.397022+00:00
-- url     : https://prove2.me/theorems/db11916a-ecc2-55cd-82af-8c7cc4ca9fbe
-- title:
--   Mass Data Kpp Vol Lemmas: Help Sng eval e ne
-- statement:
--   The Mass Data Kpp Vol Lemmas construction uses the Help Sng eval e ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/HelpSng.lean#L82-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/HelpSng.lean#L82-L87

import Mathlib
import Definitions.hex_fd.hex_7b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_Single
import Definitions.hex_14.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_HelpSng
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.MassDataKppVolLemmas
open scoped TensorProduct Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Measures Formalism.L2.SG.Sub Formalism.L2.SG.TypedSets NumberField IsDedekindDomain
open Formalism.MainNotions.S (AutInst)
variable (I : AutInst) (p : HeightOneSpectrum (𝓞 I.F))

theorem PI.MassDataKppVolLemmas.HelpSng_eval_e_ne (v : HeightOneSpectrum (𝓞 I.F)) (hv : v ≠ p) :
    tensMap (E := I.E) (evalV I.F v) (eP I p) = 0 := by sorry
