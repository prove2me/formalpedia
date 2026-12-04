-- Prove2me | Theorems.hex_78.hex_86.Thm_GroundTheory_PAdicHodge_Robba_exists_gaussNorm_pow_le
-- name    : GroundTheory.PAdicHodge.Robba.exists_gaussNorm_pow_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T19:46:26.732736+00:00
-- url     : https://prove2.me/theorems/78863fd6-0f3f-527c-b93d-86434a1b3544
-- title:
--   Robba: exists gauss Norm pow le
-- statement:
--   The Robba construction uses the exists gauss Norm pow le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeRobbaDegree.lean#L162-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeRobbaDegree.lean#L162-L191

import Mathlib
import Definitions.hex_0e.hex_1d.Def_GroundTheory_PAdicHodge_SlopeFrobenius
import Definitions.hex_43.hex_88.Def_GroundTheory_PAdicHodge_SlopePhiSub
import Definitions.hex_3f.hex_2e.Def_GroundTheory_PAdicHodge_SlopeCauchyBinet
import Definitions.hex_df.hex_62.Def_GroundTheory_PAdicHodge_SlopeRobbaDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent Module
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)]
open GroundTheory.PAdicHodge.Robba

theorem GroundTheory.PAdicHodge.Robba.exists_gaussNorm_pow_le (f : Robba K) {Q : ℕ} (hQ : 0 < Q) :
    ∃ n₀ : ℤ, ∀ᶠ ρ in 𝓝[<] (1 : ℝ),
      gaussNorm f.coeff (ρ ^ Q) ≤ ρ ^ (((Q : ℤ) - 1) * n₀) * gaussNorm f.coeff ρ := by sorry
