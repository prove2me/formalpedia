-- Prove2me | Theorems.hex_b3.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_eval_fibreQ_d1a445e39df8
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_eval_fibreQ_d1a445e39df8
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:54:30.826925+00:00
-- url     : https://prove2.me/theorems/b3c7c460-b588-5434-a2e3-a850747131a4
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles Fibre Integral Invariant eval fibre Q d1a445e39df8: P2 M Ground Theory Heights  Heights Flag Bundles Fibre Integral Invariant eval fibre Q d1a445e39df8
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles Fibre Integral Invariant eval fibre Q d1a445e39df8 construction uses the P2 M Ground Theory Heights  Heights Flag Bundles Fibre Integral Invariant eval fibre Q d1a445e39df8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreIntegralInvariant.lean#L203-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreIntegralInvariant.lean#L203-L215

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_2a.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PFibreIntegralInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MvPolynomial MeasureTheory
open scoped InnerProductSpace Pointwise
noncomputable section
open GroundTheory.Heights₂.Heights.FlagBundles.FibreIntegralInvariant

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_eval_fibreQ_d1a445e39df8 (k : ℕ) (a : Fin 3 → ℝ) (p : Sphere2 × Sphere2) :
    eval₂ (Pi.evalRingHom (fun _ : Sphere2 × Sphere2 => ℝ) p) a (fibreQ k) =
      eval ![⟪WithLp.toLp 2 a, (p.1 : E3)⟫_ℝ, ⟪WithLp.toLp 2 a, (p.2 : E3)⟫_ℝ] (gMixed k) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«FibreIntegralInvariant».«eval_fibreQ» := P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_eval_fibreQ_d1a445e39df8
