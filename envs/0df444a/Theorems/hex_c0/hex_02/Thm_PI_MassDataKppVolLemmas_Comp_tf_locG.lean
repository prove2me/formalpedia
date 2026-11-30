-- Prove2me | Theorems.hex_c0.hex_02.Thm_PI_MassDataKppVolLemmas_Comp_tf_locG
-- name    : PI.MassDataKppVolLemmas.Comp_tf_locG
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:11:11.690929+00:00
-- url     : https://prove2.me/theorems/c00200a8-10ee-5c09-a02f-28e6fff09cdb
-- title:
--   Mass Data Kpp Vol Lemmas: Comp tf loc G
-- statement:
--   The Mass Data Kpp Vol Lemmas construction uses the Comp tf loc G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/CompPiVLocGSame.lean#L71-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/CompPiVLocGSame.lean#L71-L79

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

theorem PI.MassDataKppVolLemmas.Comp_tf_locG (a : Af I.F) (ha : a * a = a) (z : I.Gf) :
    ((HA.mat (Af I.F) I.cm.sig I.J (tf I hb (locG I a z)) : GL (Fin I.n) (Af I.F ⊗[I.F] I.E)) :
      Matrix (Fin I.n) (Fin I.n) (Af I.F ⊗[I.F] I.E)) =
    locM (a ⊗ₜ[I.F] (1 : I.E)) ((HA.mat (Af I.F) I.cm.sig I.J (tf I hb z) : GL (Fin I.n) (Af I.F ⊗[I.F] I.E)) :
      Matrix (Fin I.n) (Fin I.n) (Af I.F ⊗[I.F] I.E)) := by sorry
