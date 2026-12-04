-- Prove2me | Theorems.hex_68.hex_66.Thm_Formalism_L2_SG_TermOp_IdBlocks_weil_complex
-- name    : Formalism.L2.SG.TermOp.IdBlocks.weil_complex
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:00:55.02881+00:00
-- url     : https://prove2.me/theorems/68665ac7-e788-59e7-b3fb-5b45f5c0840b
-- title:
--   Id Blocks: weil complex
-- statement:
--   The Id Blocks construction uses the weil complex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/IdBlocks.lean#L428-L455
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/IdBlocks.lean#L428-L455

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

theorem Formalism.L2.SG.TermOp.IdBlocks.weil_complex (μG μS ν : Measure G) [SFinite μS]
    (hweil : ∀ f : G → ℝ≥0∞, Measurable f → ∫⁻ x, f x ∂μG = ∫⁻ x, (∫⁻ s, f (s * x) ∂μS) ∂ν)
    (g : G → ℂ) (hg : Measurable g) (hgi : Integrable g μG) :
    (∀ᵐ x ∂ν, Integrable (fun s => g (s * x)) μS) ∧ ∫ x, g x ∂μG = ∫ x, ∫ s, g (s * x) ∂μS ∂ν := by sorry
