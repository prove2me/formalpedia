-- Prove2me | Theorems.hex_5b.hex_29.Thm_Formalism_IndefR_Eqv_Gf_fin
-- name    : Formalism.IndefR.Eqv.Gf_fin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:23:52.36738+00:00
-- url     : https://prove2.me/theorems/5b29411e-dfe4-5bb9-b93d-37457290e602
-- title:
--   Eqv: Gf fin
-- statement:
--   The Eqv construction uses the Gf fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/Sobolev2.lean#L28-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/Sobolev2.lean#L28-L41

import Definitions.hex_15.hex_70.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_SobDer
import Definitions.hex_6d.hex_99.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_Sobolev2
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
  IsDedekindDomain NumberField
open scoped TensorProduct ContDiff
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {S T : HSp D} {k : ℕ} {ψ : AddChar (AF D.host.F) ℂ}

theorem Formalism.IndefR.Eqv.Gf_fin {f : WO S T → ℂ} {L : (Fin k → ℝ) →+ WO S T} (hL : IsRealFrame L) (u : WO S T)
    (hu : eFin D • u = u) (hfu : heisO ψ S T u f = f) (x : WO S T) :
    Gf ψ L f (x + u) = fun t => ψ (-(symplOH S T x u)) * Gf ψ L f x t := by sorry
