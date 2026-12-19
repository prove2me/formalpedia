-- Prove2me | Theorems.hex_ac.hex_ee.Thm_GroundTheory_PAdicHodge_TeichLift_InfProd_map_prod
-- name    : GroundTheory.PAdicHodge.TeichLift.InfProd.map_prod
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T00:06:00.001844+00:00
-- url     : https://prove2.me/theorems/aceec88a-e6f3-5fbd-8671-96a971cf0964
-- title:
--   Inf Prod: map prod
-- statement:
--   The Inf Prod construction uses the map prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracOrbit.lean#L166-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracOrbit.lean#L166-L176

import Mathlib
import Definitions.hex_ac.hex_4f.Def_GroundTheory_PAdicHodge_WAPeriodT
import Definitions.hex_95.hex_c1.Def_GroundTheory_PAdicHodge_WABridgeGerm
import Definitions.hex_72.hex_a3.Def_GroundTheory_PAdicHodge_CauchySeqOfIncrements
import Definitions.hex_42.hex_b9.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialV
import Definitions.hex_36.hex_df.Def_GroundTheory_PAdicHodge_WAFracOrbit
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
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open Filter Topology

theorem GroundTheory.PAdicHodge.TeichLift.InfProd.map_prod {ρ0 ρ1 : Set.Ioo (0 : ℝ) 1} (F1 : T.InfProd ρ0) (F2 : T.InfProd ρ1)
    (M : T.RobbaExt ρ0 →+* T.RobbaExt ρ1) (hM : Continuous M) (h : ∀ n, M (F1.g n) = F2.g n) :
    M F1.prod = F2.prod := by sorry
