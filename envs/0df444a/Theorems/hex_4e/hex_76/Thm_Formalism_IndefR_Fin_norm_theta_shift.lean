-- Prove2me | Theorems.hex_4e.hex_76.Thm_Formalism_IndefR_Fin_norm_theta_shift
-- name    : Formalism.IndefR.Fin.norm_theta_shift
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:04:22.899925+00:00
-- url     : https://prove2.me/theorems/4e76e3de-4bbe-50f3-9e94-2dbe26700c7b
-- title:
--   Fin: norm theta shift
-- statement:
--   The Fin construction uses the norm theta shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/IntegrableOnOfPeriodic.lean#L139-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/IntegrableOnOfPeriodic.lean#L139-L141

import Definitions.hex_26.hex_b7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharLem
import Definitions.hex_5a.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFC
import Definitions.hex_3f.hex_97.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IntegrableOnOfPeriodic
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
  IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexConjugate
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ} (S T : HSp D)

theorem Formalism.IndefR.Fin.norm_theta_shift (hψ : IsStdChar D ψ (-1)) {f : MO S T → ℂ} (hf : IsThetaFunO ψ S T f)
    (a : Matrix (Fin T.rank) (Fin S.rank) D.host.E) (z : MO S T) : ‖f (ratW T S a + z)‖ = ‖f z‖ := by sorry
