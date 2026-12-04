-- Prove2me | Theorems.hex_7a.hex_be.Thm_Formalism_L2_SG_TermOp_IdBlocks_measure_decomp
-- name    : Formalism.L2.SG.TermOp.IdBlocks.measure_decomp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T09:06:55.980327+00:00
-- url     : https://prove2.me/theorems/7abe8c73-febd-5622-9028-39d08412b3ce
-- title:
--   Id Blocks: measure decomp
-- statement:
--   The Id Blocks construction uses the measure decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/IdBlocks.lean#L142-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/IdBlocks.lean#L142-L160

import Definitions.hex_6e.hex_a9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_KExpCut
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_f4.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHNeat
import Definitions.hex_f1.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdBlocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate ENNReal InnerProductSpace
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.IdBlocks
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]

theorem Formalism.L2.SG.TermOp.IdBlocks.measure_decomp (Γ P Q : Set G) (μ : Measure G) (hc : Γ.Countable) (hP : MeasurableSet P)
    (hQ : MeasurableSet Q) (hex : ∀ n, ∃ a ∈ Γ, a * n ∈ Q)
    (hun : ∀ n, ∀ a ∈ Γ, ∀ a' ∈ Γ, a * n ∈ Q → a' * n ∈ Q → a = a') :
    μ P = ∑' a : Γ, μ (P ∩ {n | (a : G) * n ∈ Q}) := by sorry
