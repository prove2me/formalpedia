-- Prove2me | Theorems.hex_ae.hex_da.Thm_P2M_PI_MassDataKppVolLemmas_Steps_bOf__Kpp_f0d6ceca3f67
-- name    : P2M_PI_MassDataKppVolLemmas_Steps_bOf__Kpp_f0d6ceca3f67
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:40:21.357675+00:00
-- url     : https://prove2.me/theorems/aeda370e-6e88-5ba8-af13-bdc4219431f5
-- title:
--   P2 M PI Mass Data Kpp Vol Lemmas Steps b Of  Kpp f0d6ceca3f67: P2 M PI Mass Data Kpp Vol Lemmas Steps b Of  Kpp f0d6ceca3f67
-- statement:
--   The P2 M PI Mass Data Kpp Vol Lemmas Steps b Of  Kpp f0d6ceca3f67 construction uses the P2 M PI Mass Data Kpp Vol Lemmas Steps b Of  Kpp f0d6ceca3f67 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/MassDataKppVolOf.lean#L53-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/MassDataKppVolOf.lean#L53-L58

import Mathlib
import Definitions.hex_30.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataInst
import Definitions.hex_9b.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_MassDataKppVolOf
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
open scoped ENNReal
variable {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I)

theorem P2M_PI_MassDataKppVolLemmas_Steps_bOf__Kpp_f0d6ceca3f67 (hK : X.LevelSubgroupCharacter) (FdN FdN' : Set X.B.I.Ginf) (u u' : D.what₂.Word)
    (X0 : Fin (2 * D.R.rS + 2) → Fin X.B.I.n → X.B.I.E) (L : LocIn (TypX X)) (A : AnIn) :
    (bOf X hb hK FdN FdN' u u' X0 L A).μKpp =
      (X.measG.μGf (KfS X : Set (HA (Af X.B.I.F) X.B.I.cm.sig X.B.I.J))).toReal /
        (∏ p : TypX X, (X.measG.μGv p.1 (Kv X.B.I.cm.sig X.B.I.J (lamS X) p.1)).toReal) *
        ∏ p : TypX X, (X.measG.μGv p.1 (compSet X.B.I.cm.sig X.B.I.J (levelUnitary X hb) p.1)).toReal := by sorry

alias «PI».«MassDataKppVolLemmas».«Steps_bOf_μKpp» := P2M_PI_MassDataKppVolLemmas_Steps_bOf__Kpp_f0d6ceca3f67
