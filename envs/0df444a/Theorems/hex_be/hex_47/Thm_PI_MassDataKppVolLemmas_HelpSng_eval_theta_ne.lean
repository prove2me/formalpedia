-- Prove2me | Theorems.hex_be.hex_47.Thm_PI_MassDataKppVolLemmas_HelpSng_eval_theta_ne
-- name    : PI.MassDataKppVolLemmas.HelpSng_eval_theta_ne
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:39:45.779571+00:00
-- url     : https://prove2.me/theorems/be47a906-e94c-577e-bd05-41c9da85d3da
-- title:
--   Mass Data Kpp Vol Lemmas: Help Sng eval theta ne
-- statement:
--   The Mass Data Kpp Vol Lemmas construction uses the Help Sng eval theta ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/HelpSng.lean#L66-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/HelpSng.lean#L66-L74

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

theorem PI.MassDataKppVolLemmas.HelpSng_eval_theta_ne (v : HeightOneSpectrum (𝓞 I.F)) (hv : v ≠ p) (t : Fv I.F p ⊗[I.F] I.E) :
    tensMap (E := I.E) (evalV I.F v) (thetaP I p t) = 0 := by sorry
