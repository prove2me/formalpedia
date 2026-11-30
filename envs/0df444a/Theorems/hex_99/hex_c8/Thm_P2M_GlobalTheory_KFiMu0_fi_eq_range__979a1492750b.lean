-- Prove2me | Theorems.hex_99.hex_c8.Thm_P2M_GlobalTheory_KFiMu0_fi_eq_range__979a1492750b
-- name    : P2M_GlobalTheory_KFiMu0_fi_eq_range__979a1492750b
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T04:18:56.92469+00:00
-- url     : https://prove2.me/theorems/99c86700-df2b-4518-8f68-809107c8a841
-- title:
--   P2 M Global Theory KFi Mu0 fi eq range  979a1492750b: P2 M Global Theory KFi Mu0 fi eq range  979a1492750b
-- statement:
--   The P2 M Global Theory KFi Mu0 fi eq range  979a1492750b construction uses the P2 M Global Theory KFi Mu0 fi eq range  979a1492750b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemberFormsStableOfReferenceTuple.lean#L8-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemberFormsStableOfReferenceTuple.lean#L8-L18

import Mathlib
import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_d3.hex_68.Def_Formalism_LocalRingCardinality_DataAmbForm
import Definitions.hex_6c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemberFormsStableOfReferenceTuple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Classical
open GlobalTheory GlobalTheory.KFiMu0

theorem P2M_GlobalTheory_KFiMu0_fi_eq_range__979a1492750b {R : Ranks} {LL : Type} [Field LL] [NumberField LL] [StarRing LL] {embLL : LL →+* ℂ} {Pl : Rows.Places LL}
    {Tau : Type} [Fintype Tau] {hc : Tau → HCParam R} {C : ColumnChain R Tau hc} {A : ColumnsAtT R C} {P : PeriodMap R C}
    (M : MemberForms LL embLL Pl Tau hc C A P) (j : ℕ) : M.Fi j = Submodule.span ℂ (Set.range (M.emb j)) := by sorry

alias «GlobalTheory».«KFiMu0».«fi_eq_range'» := P2M_GlobalTheory_KFiMu0_fi_eq_range__979a1492750b
