-- Prove2me | Theorems.hex_82.hex_ff.Thm_GlobalTheory_CuspEmb_res_mem_HA
-- name    : GlobalTheory.CuspEmb.res_mem_HA
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T14:03:24.89088+00:00
-- url     : https://prove2.me/theorems/82ff59a2-f5c9-5c95-9c6d-904d7aa320b4
-- title:
--   Cusp Emb: res mem HA
-- statement:
--   The Cusp Emb construction uses the res mem HA property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwoLevelCuspFormsRestrictHolInvariant.lean#L23-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwoLevelCuspFormsRestrictHolInvariant.lean#L23-L29

import Mathlib
import Definitions.hex_c3.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsArchOne
import Definitions.hex_c0.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_SmallUnipotentElements
import Definitions.hex_a5.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LactMemDomOfIsom
import Definitions.hex_f7.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoLevelCuspFormsRestrictHolInvariant
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds GlobalTheory.ShareOn GlobalTheory.CuspEmb
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CuspEmb
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.CuspEmb.res_mem_HA (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (U C : Type) [Group U] [MulAction U C]
    (M : TwoLevels E r U C) (la : Wt M.Ψ r) (F : C → Frame M.Ψ r → ℂ) (hF : F ∈ M.SS la) : M.res F ∈ HA M := by sorry
