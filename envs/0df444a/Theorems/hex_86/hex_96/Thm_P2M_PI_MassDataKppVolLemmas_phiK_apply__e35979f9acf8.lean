-- Prove2me | Theorems.hex_86.hex_96.Thm_P2M_PI_MassDataKppVolLemmas_phiK_apply__e35979f9acf8
-- name    : P2M_PI_MassDataKppVolLemmas_phiK_apply__e35979f9acf8
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:45:07.260774+00:00
-- url     : https://prove2.me/theorems/86965961-14a4-44a4-95ce-1188838ee419
-- title:
--   P2 M PI Mass Data Kpp Vol Lemmas phi K apply  e35979f9acf8: P2 M PI Mass Data Kpp Vol Lemmas phi K apply  e35979f9acf8
-- statement:
--   The P2 M PI Mass Data Kpp Vol Lemmas phi K apply  e35979f9acf8 construction uses the P2 M PI Mass Data Kpp Vol Lemmas phi K apply  e35979f9acf8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/IdxProd.lean#L94-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/IdxProd.lean#L94-L95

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

theorem P2M_PI_MassDataKppVolLemmas_phiK_apply__e35979f9acf8 (x : KsetSub X.B.I) (p : TypX X) :
    ((phiK X hb x p : KvS X p) : HA (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J) = piV X.B.I p.1 (tf X.B.I hb x.1) := by sorry

alias «PI».«MassDataKppVolLemmas».«phiK_apply₂» := P2M_PI_MassDataKppVolLemmas_phiK_apply__e35979f9acf8
