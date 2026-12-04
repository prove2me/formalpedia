-- Prove2me | Theorems.hex_83.hex_25.Thm_Formalism_IndefR_Fin_svnSchurO_of
-- name    : Formalism.IndefR.Fin.svnSchurO_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:12:04.849013+00:00
-- url     : https://prove2.me/theorems/83255d34-6344-507b-8b2a-2c34723c7a5b
-- title:
--   Fin: svn Schur O of
-- statement:
--   The Fin construction uses the svn Schur O of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/IntegrableOnOfPeriodic.lean#L295-L386
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/IntegrableOnOfPeriodic.lean#L295-L386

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

theorem Formalism.IndefR.Fin.svnSchurO_of (hK : KernelId D)
    (hH : ∀ (w : MO S T) (f : MO S T → ℂ), IsThetaFunO ψ S T f → IsThetaFunO ψ S T (heisO ψ S T w f))
    (hψ : IsStdChar D ψ (-1)) : SvNSchurO ψ S T := by sorry
