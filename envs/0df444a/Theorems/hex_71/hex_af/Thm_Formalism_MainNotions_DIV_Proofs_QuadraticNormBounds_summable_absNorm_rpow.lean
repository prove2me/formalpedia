-- Prove2me | Theorems.hex_71.hex_af.Thm_Formalism_MainNotions_DIV_Proofs_QuadraticNormBounds_summable_absNorm_rpow
-- name    : Formalism.MainNotions.DIV.Proofs.QuadraticNormBounds.summable_absNorm_rpow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:50:42.967505+00:00
-- url     : https://prove2.me/theorems/71af674e-1e37-5f16-807b-52f833ae2dd3
-- title:
--   Quadratic Norm Bounds: summable abs Norm rpow
-- statement:
--   The Quadratic Norm Bounds construction uses the summable abs Norm rpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/SummableAbsNormRpow.lean#L77-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/SummableAbsNormRpow.lean#L77-L115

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

theorem Formalism.MainNotions.DIV.Proofs.QuadraticNormBounds.summable_absNorm_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun w : HeightOneSpectrum (𝓞 K) => ((Ideal.absNorm w.asIdeal : ℕ) : ℝ) ^ (-σ)) := by sorry
