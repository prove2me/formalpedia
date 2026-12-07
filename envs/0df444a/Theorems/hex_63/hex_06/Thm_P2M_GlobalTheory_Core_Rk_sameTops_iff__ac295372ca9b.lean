-- Prove2me | Theorems.hex_63.hex_06.Thm_P2M_GlobalTheory_Core_Rk_sameTops_iff__ac295372ca9b
-- name    : P2M_GlobalTheory_Core_Rk_sameTops_iff__ac295372ca9b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:14:44.066953+00:00
-- url     : https://prove2.me/theorems/63064f47-5c9d-5d4a-aedd-555668baf107
-- title:
--   P2 M Global Theory Core Rk same Tops iff  ac295372ca9b: P2 M Global Theory Core Rk same Tops iff  ac295372ca9b
-- statement:
--   The P2 M Global Theory Core Rk same Tops iff  ac295372ca9b construction uses the P2 M Global Theory Core Rk same Tops iff  ac295372ca9b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/RankConditionRankOneIffEqZero.lean#L16-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/RankConditionRankOneIffEqZero.lean#L16-L42

import Mathlib
import Definitions.hex_4c.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealisedChainTorusEq
import Definitions.hex_32.hex_eb.Def_Formalism_SharpRestriction_FamCore
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Definitions.hex_e7.hex_7d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowGat
import Definitions.hex_8d.hex_af.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowW
import Definitions.hex_bc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyRecordOfLocStage
import Definitions.hex_54.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvdOfEqMulIntegral
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RankConditionRankOneIffEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ NumberField Module

theorem P2M_GlobalTheory_Core_Rk_sameTops_iff__ac295372ca9b {D D' : D7} (L : SizeData₂ D) (L' : SizeData₂ D') (hk : D.R.k = D'.R.k) :
    SameTops D D' ↔ ∀ (t : D.host.TT) (t' : D'.host.TT),
      (t : D.R.A).val = (t' : D'.R.A).val → L.aT t = L'.aT t' ∧ L.bT t = L'.bT t' := by sorry

alias «GlobalTheory».«Core».«Rk».«sameTops_iff₂» := P2M_GlobalTheory_Core_Rk_sameTops_iff__ac295372ca9b
