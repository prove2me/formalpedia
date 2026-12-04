-- Prove2me | Theorems.hex_cc.hex_e5.Thm_GlobalTheory_CobEdges_killCompl_inl_threeGroupsSecondVariables
-- name    : GlobalTheory.CobEdges.killCompl_inl_threeGroupsSecondVariables
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:01:33.92624+00:00
-- url     : https://prove2.me/theorems/cce5a582-690c-597d-bfea-66fa5589b122
-- title:
--   Cob Edges: kill Compl inl three Groups Second Variables
-- statement:
--   The Cob Edges construction uses the kill Compl inl three Groups Second Variables property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffEdgesMemOfCoboundaryTwoCoeffsInIdeal.lean#L201-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffEdgesMemOfCoboundaryTwoCoeffsInIdeal.lean#L201-L203

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_22.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffEdgesMemOfCoboundaryTwoCoeffsInIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog
open GlobalTheory GlobalTheory.CobEdges
variable {Q : Type} [CommRing Q] {d : ℕ}

theorem GlobalTheory.CobEdges.killCompl_inl_threeGroupsSecondVariables : (fun i => killCompl (Function.Embedding.inl : Fin d ↪ Fin d ⊕ (Fin d ⊕ Fin d))
    (x2 (R := Q) (d := d) i)) = fun _ => 0 := by sorry
