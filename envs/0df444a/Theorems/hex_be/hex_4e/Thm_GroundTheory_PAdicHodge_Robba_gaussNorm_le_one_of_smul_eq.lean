-- Prove2me | Theorems.hex_be.hex_4e.Thm_GroundTheory_PAdicHodge_Robba_gaussNorm_le_one_of_smul_eq
-- name    : GroundTheory.PAdicHodge.Robba.gaussNorm_le_one_of_smul_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T19:46:17.947561+00:00
-- url     : https://prove2.me/theorems/be4e8bb8-9f6d-58df-8389-7e7d8bafc406
-- title:
--   Robba: gauss Norm le one of smul eq
-- statement:
--   The Robba construction uses the gauss Norm le one of smul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeRobbaDegree.lean#L223-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeRobbaDegree.lean#L223-L264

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

theorem GroundTheory.PAdicHodge.Robba.gaussNorm_le_one_of_smul_eq {ψ : Robba K →+* Robba K} {Q : ℕ} (hψ : IsGaussScaling ψ Q)
    (hQ : 0 < Q) {ι : Type*} [Fintype ι] {x : ι → Robba K} (hx : x ≠ 0)
    {B : Matrix ι ι (Robba K)} (hB : ∀ i j, B i j ∈ intBounded K) {l : Robba K}
    (hl : l ∈ bounded K) (h : ∀ i, l * x i = ∑ j, B i j * ψ (x j)) : norm1 l ≤ 1 := by sorry
