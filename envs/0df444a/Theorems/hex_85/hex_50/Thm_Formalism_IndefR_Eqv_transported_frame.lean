-- Prove2me | Theorems.hex_85.hex_50.Thm_Formalism_IndefR_Eqv_transported_frame
-- name    : Formalism.IndefR.Eqv.transported_frame
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:20:10.786146+00:00
-- url     : https://prove2.me/theorems/8550ce8a-38e9-5800-90c7-3df7036b2e45
-- title:
--   Eqv: transported frame
-- statement:
--   The Eqv construction uses the transported frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/TransportedFrame.lean#L22-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/TransportedFrame.lean#L22-L37

import Definitions.hex_8a.hex_90.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_EFinSmulEqOfFinPart
import Definitions.hex_fe.hex_d6.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_NormIterFderivApplyLe
import Definitions.hex_6b.hex_5d.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_TransportedFrame
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField Filter Topology
open scoped TensorProduct ContDiff
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {S T : HSp D} {k : ℕ}

theorem Formalism.IndefR.Eqv.transported_frame {L : (Fin k → ℝ) →+ WO S T} {P : WO S T →+ (Fin k → ℝ)} (hL : IsRealFrame L)
    (hPc : Continuous P) (hLP : ∀ w, L (P w) = eInf D • w) (g : GA D S) (h : GA D T) :
    IsRealFrame ((actOAdd g⁻¹ h⁻¹).comp L) ∧ Continuous (P.comp (actOAdd g h)) ∧
      ∀ w, ((actOAdd g⁻¹ h⁻¹).comp L) ((P.comp (actOAdd g h)) w) = eInf D • w := by sorry
