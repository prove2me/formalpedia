-- Prove2me | Theorems.hex_69.hex_c7.Thm_GroundTheory_PAdicHodge_TeichLift_TeichIso_annMap_coeAnn
-- name    : GroundTheory.PAdicHodge.TeichLift.TeichIso.annMap_coeAnn
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T16:19:55.290176+00:00
-- url     : https://prove2.me/theorems/69c7eebe-bb11-51e6-809a-f37cee82b15e
-- title:
--   Teich Iso: ann Map coe Ann
-- statement:
--   The Teich Iso construction uses the ann Map coe Ann property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracAnn.lean#L509-L510
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracAnn.lean#L509-L510

import Mathlib
import Definitions.hex_ac.hex_9c.Def_GroundTheory_PAdicHodge_ExtRobbaEigenGlue
import Definitions.hex_27.hex_9d.Def_GroundTheory_PAdicHodge_ExtRobbaIsoLift
import Definitions.hex_77.hex_18.Def_GroundTheory_PAdicHodge_WAFracAnn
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
open Laurent Filter Topology UniformSpace Uniformity
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  (ρ0 : Set.Ioo (0 : ℝ) 1) (σ0 : Set.Ioc (0 : ℝ) ρ0)
variable {ρ0 σ0}
open GroundTheory.PAdicHodge.TeichLift.TeichIso
variable {T} (G : T.TeichIso)

theorem GroundTheory.PAdicHodge.TeichLift.TeichIso.annMap_coeAnn (b : T.Econ ρ0) : G.annMap (T.coeAnn (σ0 := σ0) b) = T.coeAnn (G.econMap ρ0 b) := by sorry
