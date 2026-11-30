-- Prove2me | Theorems.hex_d5.hex_3f.Thm_GlobalTheory_CapelliFreeAction_map_qdet
-- name    : GlobalTheory.CapelliFreeAction.map_qdet
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:18:44.93305+00:00
-- url     : https://prove2.me/theorems/d53fd223-25a7-5157-b122-a8a8cc700254
-- title:
--   Capelli Free Action: map qdet
-- statement:
--   The Capelli Free Action construction uses the map qdet property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FreeAlgebraActionCapelliDeterminantEqOperator.lean#L11-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FreeAlgebraActionCapelliDeterminantEqOperator.lean#L11-L21

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
import Definitions.hex_af.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FreeAlgebraActionCapelliDeterminantEqOperator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.CapelliFreeAction

theorem GlobalTheory.CapelliFreeAction.map_qdet {A B : Type} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B] {n : ℕ}
    (φ : A →ₐ[ℂ] B) (E : Fin n → Fin n → A) (u : ℂ) :
    φ (Formalism.REAL.qdet E u) = Formalism.REAL.qdet (fun a b => φ (E a b)) u := by sorry
