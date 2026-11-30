-- Prove2me | Theorems.hex_9f.hex_0d.Thm_Formalism_MainNotions_DIV_Proofs_QuadraticNormBounds_lseries_summable
-- name    : Formalism.MainNotions.DIV.Proofs.QuadraticNormBounds.lseries_summable
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:19:11.864414+00:00
-- url     : https://prove2.me/theorems/9f0d4946-5f83-5bf4-b0b7-180f480d8604
-- title:
--   Quadratic Norm Bounds: lseries summable
-- statement:
--   The Quadratic Norm Bounds construction uses the lseries summable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/SummableAbsNormRpow.lean#L66-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/SummableAbsNormRpow.lean#L66-L75

import Mathlib
import Definitions.hex_80.hex_99.Def_Formalism_SharpRestriction_Divisibility_FunctionModelRallisFromInputs
import Definitions.hex_98.hex_eb.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_SummableAbsNormRpow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology Asymptotics
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Proofs Formalism.MainNotions.DIV.Proofs.QuadraticNormBounds
variable (K : Type) [Field K] [NumberField K]

theorem Formalism.MainNotions.DIV.Proofs.QuadraticNormBounds.lseries_summable {σ : ℝ} (hσ : 1 < σ) :
    LSeriesSummable (fun n => ((Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) : ℂ)) (σ : ℂ) := by sorry
