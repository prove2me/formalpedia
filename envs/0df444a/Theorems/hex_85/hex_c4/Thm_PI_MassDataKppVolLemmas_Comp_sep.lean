-- Prove2me | Theorems.hex_85.hex_c4.Thm_PI_MassDataKppVolLemmas_Comp_sep
-- name    : PI.MassDataKppVolLemmas.Comp_sep
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:11:10.774351+00:00
-- url     : https://prove2.me/theorems/85c4fa47-e22d-5837-beb3-7c36090d3699
-- title:
--   Mass Data Kpp Vol Lemmas: Comp sep
-- statement:
--   The Mass Data Kpp Vol Lemmas construction uses the Comp sep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/CompPiVLocGSame.lean#L117-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/CompPiVLocGSame.lean#L117-L130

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
variable (hb : Formalism.L2.SG.AdBridge.AdBridgeIso I)

theorem PI.MassDataKppVolLemmas.Comp_sep (p : HeightOneSpectrum (𝓞 I.F)) (z w : I.Gf)
    (h : piV I p (tf I hb z) = piV I p (tf I hb w)) : locG I (chi I p) z = locG I (chi I p) w := by sorry
