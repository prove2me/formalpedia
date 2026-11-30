-- Prove2me | Theorems.hex_7e.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreRepresentatives_eval_smul_d2f3f026fab4
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreRepresentatives_eval_smul_d2f3f026fab4
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:16:55.585076+00:00
-- url     : https://prove2.me/theorems/7e2cbd52-41e9-4dd1-bee0-a9075e716e82
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Representatives eval smul d2f3f026fab4: P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Representatives eval smul d2f3f026fab4
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Representatives eval smul d2f3f026fab4 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Representatives eval smul d2f3f026fab4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PFibreRepresentatives.lean#L35-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PFibreRepresentatives.lean#L35-L45

import Mathlib
import Definitions.hex_d5.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreRepresentatives
import Definitions.hex_60.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsAvoidFormFinite
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_db.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PCurvePointsFinite
import Definitions.hex_aa.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PFibreRepresentatives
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.FibreRepresentatives
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreRepresentatives_eval_smul_d2f3f026fab4 {s : MRingOver ℂ ι} {a : K → ℕ} (hs : IsMultiHomog s a) (r : K → ℂ)
    (z : (Σ k, ι k) → ℂ) : eval (fun p => r p.1 * z p) s = (∏ k, r k ^ a k) * eval z s := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«FibreRepresentatives».«eval_smul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreRepresentatives_eval_smul_d2f3f026fab4
