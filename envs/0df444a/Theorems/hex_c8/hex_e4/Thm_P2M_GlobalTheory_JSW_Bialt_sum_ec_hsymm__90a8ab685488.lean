-- Prove2me | Theorems.hex_c8.hex_e4.Thm_P2M_GlobalTheory_JSW_Bialt_sum_ec_hsymm__90a8ab685488
-- name    : P2M_GlobalTheory_JSW_Bialt_sum_ec_hsymm__90a8ab685488
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:00:55.669198+00:00
-- url     : https://prove2.me/theorems/c8e4dd28-3623-5676-89fe-6610bf43d17c
-- title:
--   P2 M Global Theory JSW Bialt sum ec hsymm  90a8ab685488: P2 M Global Theory JSW Bialt sum ec hsymm  90a8ab685488
-- statement:
--   The P2 M Global Theory JSW Bialt sum ec hsymm  90a8ab685488 construction uses the P2 M Global Theory JSW Bialt sum ec hsymm  90a8ab685488 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchurMulDetEqDet.lean#L48-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchurMulDetEqDet.lean#L48-L65

import Mathlib
import Definitions.hex_f6.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAddHaarMeasureVolumeLie
import Definitions.hex_9f.hex_7b.Def_Formalism_ArtinHasse_ArtinHasseProofs_SymmSeries
import Definitions.hex_44.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchurMulDetEqDet
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.Bialt

theorem P2M_GlobalTheory_JSW_Bialt_sum_ec_hsymm__90a8ab685488 {n : ℕ} (i : Fin n) (a : ℕ) :
    ∑ r ∈ range n, ec n i r * (if a < r then 0 else MvPolynomial.hsymm (Fin n) ℤ (a - r)) =
      MvPolynomial.X i ^ a := by sorry

alias «GlobalTheory».«JSW».«Bialt».«sum_ec_hsymm'» := P2M_GlobalTheory_JSW_Bialt_sum_ec_hsymm__90a8ab685488
