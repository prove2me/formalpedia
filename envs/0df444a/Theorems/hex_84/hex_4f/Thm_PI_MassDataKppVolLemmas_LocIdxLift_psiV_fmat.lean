-- Prove2me | Theorems.hex_84.hex_4f.Thm_PI_MassDataKppVolLemmas_LocIdxLift_psiV_fmat
-- name    : PI.MassDataKppVolLemmas.LocIdxLift_psiV_fmat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:38:39.041457+00:00
-- url     : https://prove2.me/theorems/844fc0e7-b445-52b0-9df9-c6aaa55f2281
-- title:
--   Mass Data Kpp Vol Lemmas: Loc Idx Lift psi V fmat
-- statement:
--   The Mass Data Kpp Vol Lemmas construction uses the Loc Idx Lift psi V fmat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/LocIdxLift.lean#L148-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/LocIdxLift.lean#L148-L153

import Mathlib
import Definitions.hex_6b.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_CompPiVLocGSame
import Definitions.hex_0c.hex_b3.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_BridgeFinK
import Definitions.hex_ca.hex_d6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocIdxLift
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Measures Formalism.L2.SG.Sub NumberField IsDedekindDomain
open Formalism.MainNotions.S (AutInst)
variable (I : AutInst)
variable (hb : Formalism.L2.SG.AdBridge.AdBridgeIso I)

theorem PI.MassDataKppVolLemmas.LocIdxLift_psiV_fmat (v : HeightOneSpectrum (𝓞 I.F)) (x : I.Gf) :
    (I.fmat x).map (PI.FinKW.psiV I v) =
      ((HA.mat (Fv I.F v) I.cm.sig I.J (piV I v (tf I hb x)) : GL (Fin I.n) (Fv I.F v ⊗[I.F] I.E)) :
        Matrix (Fin I.n) (Fin I.n) (Fv I.F v ⊗[I.F] I.E)) := by sorry
