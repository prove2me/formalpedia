-- Prove2me | Theorems.hex_d7.hex_e9.Thm_GlobalTheory_MixPer_JacHom_eq_zero_of_eq_neg
-- name    : GlobalTheory.MixPer.JacHom.eq_zero_of_eq_neg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T20:49:39.590239+00:00
-- url     : https://prove2.me/theorems/d7e94a31-ffd8-5b69-b146-106579bce95d
-- title:
--   Jac Hom: eq zero of eq neg
-- statement:
--   The Jac Hom construction uses the eq zero of eq neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/JacobiActionTargetFlagUnipotentHomEquivariant.lean#L56-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/JacobiActionTargetFlagUnipotentHomEquivariant.lean#L56-L62

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_71.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacobiActionTargetFlagUnipotentHomEquivariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.MixModel GlobalTheory.MixPer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.MixPer GlobalTheory.MixPer.JacHom
variable {D : D7}
variable {S T : HSp D}

theorem GlobalTheory.MixPer.JacHom.eq_zero_of_eq_neg {x : AF D.host.F} (h : x = -x) : x = 0 := by sorry
