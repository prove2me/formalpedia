-- Prove2me | Theorems.hex_b5.hex_c2.Thm_Formalism_IndefR_Eqv_Gf_rat
-- name    : Formalism.IndefR.Eqv.Gf_rat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:24:20.446712+00:00
-- url     : https://prove2.me/theorems/b5c28a5b-cfba-5ecb-b7cf-322571725b87
-- title:
--   Eqv: Gf rat
-- statement:
--   The Eqv construction uses the Gf rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/Sobolev2.lean#L18-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/Sobolev2.lean#L18-L26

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

theorem Formalism.IndefR.Eqv.Gf_rat {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f) (L : (Fin k → ℝ) →+ WO S T)
    (γ : Matrix (Fin T.rank) (Fin S.rank) D.host.E) (x : WO S T) :
    Gf ψ L f (ratW T S γ + x) = fun t => ψ (-(symplOH S T (ratW T S γ) x)) * Gf ψ L f x t := by sorry
