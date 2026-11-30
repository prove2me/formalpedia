-- Prove2me | Theorems.hex_b6.hex_a2.Thm_P2M_GlobalTheory_Count_SubquotFrame_map_mulVec__eca49ae505d1
-- name    : P2M_GlobalTheory_Count_SubquotFrame_map_mulVec__eca49ae505d1
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:10:16.34052+00:00
-- url     : https://prove2.me/theorems/b6a27db6-1f5e-5fd4-bf04-15c65b371258
-- title:
--   P2 M Global Theory Count Subquot Frame map mul Vec  eca49ae505d1: P2 M Global Theory Count Subquot Frame map mul Vec  eca49ae505d1
-- statement:
--   The P2 M Global Theory Count Subquot Frame map mul Vec  eca49ae505d1 construction uses the P2 M Global Theory Count Subquot Frame map mul Vec  eca49ae505d1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SubquotientCoveringRadiusRealPlaces.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SubquotientCoveringRadiusRealPlaces.lean#L12-L15

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_aa.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_CenteredPerpendicularSets
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_cf.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointMajorantFramesGiveMajorants
import Definitions.hex_a5.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoveringRadiusHomSubquotientSublatticeStatement
import Definitions.hex_4b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SubquotientCoveringRadiusRealPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count GlobalTheory.IndefiniteRowSideFullHecke.CenteredPerpendicularSets Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField Finset
open GlobalTheory GlobalTheory.Count GlobalTheory.Count.SubquotFrame

theorem P2M_GlobalTheory_Count_SubquotFrame_map_mulVec__eca49ae505d1 {n : ℕ} (σ : ℂ →+* ℂ) (M : Matrix (Fin n) (Fin n) ℂ) (u : Fin n → ℂ) :
    M.map σ *ᵥ (fun i => σ (u i)) = fun i => σ ((M *ᵥ u) i) := by sorry

alias «GlobalTheory».«Count».«SubquotFrame».«map_mulVec'» := P2M_GlobalTheory_Count_SubquotFrame_map_mulVec__eca49ae505d1
