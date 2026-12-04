-- Prove2me | Theorems.hex_9a.hex_fa.Thm_Formalism_IndefR_Eqv_beta_poly
-- name    : Formalism.IndefR.Eqv.beta_poly
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:51:08.779022+00:00
-- url     : https://prove2.me/theorems/9afa7d42-7e33-54f4-bf98-b8f4a5aa0f01
-- title:
--   Eqv: beta poly
-- statement:
--   The Eqv construction uses the beta poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/ContReal.lean#L29-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/ContReal.lean#L29-L53

import Definitions.hex_6d.hex_99.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_Sobolev2
import Definitions.hex_5e.hex_c6.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContReal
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
variable {D : D7} {S T : HSp D} {k : ℕ}
variable (Λ : Ainf D.host.F →+ ℂ) (hΛ : Continuous Λ) (L : (Fin k → ℝ) →+ WO S T) (hL : Continuous L)
include hΛ hL

theorem Formalism.IndefR.Eqv.beta_poly (s t : Fin k → ℝ) :
    Λ (symplOH S T (L s) (L t)).1 = ∑ i, ∑ j, s i * t j * Λ (symplOH S T (L (ev i)) (L (ev j))).1 := by sorry
