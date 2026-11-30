-- Prove2me | Theorems.hex_be.hex_be.Thm_PI_MassDataKppVolLemmas_Comp_chi_orth
-- name    : PI.MassDataKppVolLemmas.Comp_chi_orth
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:11:08.736831+00:00
-- url     : https://prove2.me/theorems/bebe4b98-5b26-53f2-9763-996a078c7d75
-- title:
--   Mass Data Kpp Vol Lemmas: Comp chi orth
-- statement:
--   The Mass Data Kpp Vol Lemmas construction uses the Comp chi orth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/CompPiVLocGSame.lean#L46-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/CompPiVLocGSame.lean#L46-L52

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

theorem PI.MassDataKppVolLemmas.Comp_chi_orth (p q : HeightOneSpectrum (𝓞 I.F)) (hpq : p ≠ q) : chi I p * chi I q = 0 := by sorry
