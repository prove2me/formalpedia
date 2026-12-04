-- Prove2me | Theorems.hex_90.hex_90.Thm_GlobalTheory_IntUnitCpt_mul_cong
-- name    : GlobalTheory.IntUnitCpt.mul_cong
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T03:20:53.89748+00:00
-- url     : https://prove2.me/theorems/90909fff-9870-52ba-862f-24cdae6f2456
-- title:
--   Int Unit Cpt: mul cong
-- statement:
--   The Int Unit Cpt construction uses the mul cong property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsCompactIntegralUnitaryFinitePart.lean#L34-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsCompactIntegralUnitaryFinitePart.lean#L34-L42

import Definitions.hex_e9.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsRealCoord
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_ef.hex_ef.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_LocalPointData
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_84.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsCompactIntegralUnitaryFinitePart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Formalism.MainNotions.S GlobalTheory.CuspGeo GlobalTheory.ClassFin
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.IntUnitCpt
open Formalism.MainNotions.LeviCoordinates

theorem GlobalTheory.IntUnitCpt.mul_cong {E : Type} [Field E] [NumberField E] {n : ℕ} (M : ℕ) {C D : Matrix (Fin n) (Fin n) E}
    (hC : ∀ i j, IsIntegral ℤ (C i j)) (hD : ∀ i j, ∃ b : E, IsIntegral ℤ b ∧ D i j = (M : E) * b) :
    ∀ i j, ∃ a : E, IsIntegral ℤ a ∧ (C * D) i j = (M : E) * a := by sorry
