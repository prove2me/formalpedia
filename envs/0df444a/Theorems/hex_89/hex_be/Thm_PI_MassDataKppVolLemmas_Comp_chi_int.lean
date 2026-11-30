-- Prove2me | Theorems.hex_89.hex_be.Thm_PI_MassDataKppVolLemmas_Comp_chi_int
-- name    : PI.MassDataKppVolLemmas.Comp_chi_int
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:11:17.199645+00:00
-- url     : https://prove2.me/theorems/89be52b4-1219-54e6-86e7-8612b0653a88
-- title:
--   Mass Data Kpp Vol Lemmas: Comp chi int
-- statement:
--   The Mass Data Kpp Vol Lemmas construction uses the Comp chi int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/CompPiVLocGSame.lean#L54-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/CompPiVLocGSame.lean#L54-L58

import Mathlib
import Definitions.hex_08.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_Bridge
import Definitions.hex_a7.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocBEOfNatCast
import Definitions.hex_6b.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_CompPiVLocGSame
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Measures NumberField IsDedekindDomain
open Formalism.MainNotions.S (AutInst)
variable (I : AutInst)

theorem PI.MassDataKppVolLemmas.Comp_chi_int (p : HeightOneSpectrum (𝓞 I.F)) : chi I p ∈ Formalism.UG.intAd I.F := by sorry
