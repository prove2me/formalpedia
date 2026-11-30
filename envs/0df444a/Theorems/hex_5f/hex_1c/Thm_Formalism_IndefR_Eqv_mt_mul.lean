-- Prove2me | Theorems.hex_5f.hex_1c.Thm_Formalism_IndefR_Eqv_mt_mul
-- name    : Formalism.IndefR.Eqv.mt_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:28:45.480774+00:00
-- url     : https://prove2.me/theorems/5f1c7a6f-6624-5f99-9758-1262027346a6
-- title:
--   Eqv: mt mul
-- statement:
--   The Eqv construction uses the mt mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/GrowthNorm.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/GrowthNorm.lean#L18-L19

import Definitions.hex_d9.hex_9a.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ThetaGrowthRatNorm
import Definitions.hex_53.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GrowthNorm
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
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.IndefR.Eqv.mt_mul (V : HSp D) (a b : GA D V) : mt V (a * b) = mt V a * mt V b := by sorry
