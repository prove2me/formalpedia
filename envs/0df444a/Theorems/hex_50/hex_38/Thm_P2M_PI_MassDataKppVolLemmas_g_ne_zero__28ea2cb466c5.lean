-- Prove2me | Theorems.hex_50.hex_38.Thm_P2M_PI_MassDataKppVolLemmas_g_ne_zero__28ea2cb466c5
-- name    : P2M_PI_MassDataKppVolLemmas_g_ne_zero__28ea2cb466c5
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:39:27.638513+00:00
-- url     : https://prove2.me/theorems/5038994c-0008-526e-93d6-a9ce3b42fb45
-- title:
--   P2 M PI Mass Data Kpp Vol Lemmas g ne zero  28ea2cb466c5: P2 M PI Mass Data Kpp Vol Lemmas g ne zero  28ea2cb466c5
-- statement:
--   The P2 M PI Mass Data Kpp Vol Lemmas g ne zero  28ea2cb466c5 construction uses the P2 M PI Mass Data Kpp Vol Lemmas g ne zero  28ea2cb466c5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/IdxProd.lean#L105-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/IdxProd.lean#L105-L105

import Mathlib
import Definitions.hex_9b.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_MassDataKppVolOf
import Definitions.hex_08.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_Bridge
import Definitions.hex_11.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocKMem
import Definitions.hex_6b.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_CompPiVLocGSame
import Definitions.hex_a3.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_CstNatCastApply
import Definitions.hex_fd.hex_7b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_Single
import Definitions.hex_2f.hex_a1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_IdxProd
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
open scoped TensorProduct
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets NumberField IsDedekindDomain
  Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
open Formalism.MainNotions.S (AutInst)
variable {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I)

theorem P2M_PI_MassDataKppVolLemmas_g_ne_zero__28ea2cb466c5 (i : Fin 2) : D.host.g i ≠ 0 := by sorry

alias «PI».«MassDataKppVolLemmas».«g_ne_zero₂» := P2M_PI_MassDataKppVolLemmas_g_ne_zero__28ea2cb466c5
