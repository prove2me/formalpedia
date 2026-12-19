-- Prove2me | Theorems.hex_bc.hex_17.Thm_GroundTheory_PAdicHodge_TeichLift_InfProd_prod_dvd_of_g
-- name    : GroundTheory.PAdicHodge.TeichLift.InfProd.prod_dvd_of_g
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T00:04:56.049084+00:00
-- url     : https://prove2.me/theorems/bc17ce24-659c-568a-a37c-643c65131f77
-- title:
--   Inf Prod: prod dvd of g
-- statement:
--   The Inf Prod construction uses the prod dvd of g property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracOrbit.lean#L178-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracOrbit.lean#L178-L187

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

theorem GroundTheory.PAdicHodge.TeichLift.InfProd.prod_dvd_of_g {ρ0 : Set.Ioo (0 : ℝ) 1} (F1 F2 : T.InfProd ρ0)
    (h : ∀ n, ∃ w w' : T.RobbaExt ρ0, F1.g n = F2.g n * w ∧ w * w' = 1) : F1.prod ∣ F2.prod := by sorry
