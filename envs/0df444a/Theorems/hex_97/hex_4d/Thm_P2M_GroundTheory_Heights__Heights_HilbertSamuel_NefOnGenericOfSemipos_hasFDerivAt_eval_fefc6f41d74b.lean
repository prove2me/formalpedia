-- Prove2me | Theorems.hex_97.hex_4d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefOnGenericOfSemipos_hasFDerivAt_eval_fefc6f41d74b
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefOnGenericOfSemipos_hasFDerivAt_eval_fefc6f41d74b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T23:09:50.431239+00:00
-- url     : https://prove2.me/theorems/974d039d-99d6-5f29-83e0-f9db151eb04d
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Nef On Generic Of Semipos has FDeriv At eval fefc6f41d74b: P2 M Ground Theory Heights  Heights Hilbert Samuel Nef On Generic Of Semipos has FDeriv At
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Nef On Generic Of Semipos has FDeriv At eval fefc6f41d74b construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Nef On Generic Of Semipos has FDeriv At eval fefc6f41d74b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PNefOnGenericOfSemipos.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PNefOnGenericOfSemipos.lean#L18-L21

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_06.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterOsgood
import Definitions.hex_9b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFS
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_32.hex_f9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FrechetDerivEvaluation
import Definitions.hex_7f.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNefOnGenericOfSemipos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Topology
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.NefOnGenericOfSemipos

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefOnGenericOfSemipos_hasFDerivAt_eval_fefc6f41d74b {σ : Type*} [Fintype σ] (g : MvPolynomial σ ℂ) (z : σ → ℂ) :
    HasFDerivAt (fun x : σ → ℂ => eval x g)
      (∑ i, eval z (pderiv i g) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : σ => ℂ) i) z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«NefOnGenericOfSemipos».«hasFDerivAt_eval» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefOnGenericOfSemipos_hasFDerivAt_eval_fefc6f41d74b
