-- Prove2me | Theorems.hex_b0.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_IsArithVar_eq_of_le_572a15314c7c
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_IsArithVar_eq_of_le_572a15314c7c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:22:36.303444+00:00
-- url     : https://prove2.me/theorems/b0a1750a-98b6-538a-9a6a-89101ebab098
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Is Arith Var eq of le 572a15314c7c: P2 M Ground Theory Heights  Heights Hilbert Samuel Is Arith Var eq of le 572a15314c7c
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Is Arith Var eq of le 572a15314c7c construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Is Arith Var eq of le 572a15314c7c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsKodairaGeneric.lean#L43-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsKodairaGeneric.lean#L43-L55

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_b4.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKodairaGeneric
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_IsArithVar_eq_of_le_572a15314c7c {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
    {P W : Ideal (MRing ι)} {d : ℕ} (hP : IsArithVar P d) (hW : IsArithVar W d) (hPW : P ≤ W) : P = W := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«IsArithVar».«eq_of_le» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_IsArithVar_eq_of_le_572a15314c7c
