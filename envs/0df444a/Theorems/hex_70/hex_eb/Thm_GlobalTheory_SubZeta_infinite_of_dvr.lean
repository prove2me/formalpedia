-- Prove2me | Theorems.hex_70.hex_eb.Thm_GlobalTheory_SubZeta_infinite_of_dvr
-- name    : GlobalTheory.SubZeta.infinite_of_dvr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:04:19.911209+00:00
-- url     : https://prove2.me/theorems/70eba91a-6bb3-469a-8967-1b93dd80f46a
-- title:
--   Sub Zeta: infinite of dvr
-- statement:
--   The Sub Zeta construction uses the infinite of dvr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SumSublatticeIndexRpowLeSolomon.lean#L51-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SumSublatticeIndexRpowLeSolomon.lean#L51-L54

import Mathlib
import Definitions.hex_8d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumSublatticeIndexRpowLeSolomon
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators
open GlobalTheory GlobalTheory.SubZeta
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem GlobalTheory.SubZeta.infinite_of_dvr : Infinite O := by sorry
