-- Prove2me | Theorems.hex_6d.hex_4d.Thm_GlobalTheory_PrinTwo_Irr_unram_congr
-- name    : GlobalTheory.PrinTwo.Irr.unram_congr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:03:27.384+00:00
-- url     : https://prove2.me/theorems/6d4d3d5a-772c-5837-a9a3-fe5227634747
-- title:
--   Irr: unram congr
-- statement:
--   The Irr construction uses the unram congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrincipalSeriesIrreducibleUnram.lean#L23-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrincipalSeriesIrreducibleUnram.lean#L23-L30

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
import Definitions.hex_35.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedPrincipalSeriesNonzeroAtOneStatement
import Definitions.hex_75.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalSeriesZeroOfCoordinateZeroStatement
import Definitions.hex_8d.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalSeriesCoordinateLocallyConstantStatement
import Definitions.hex_22.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalSeriesCoordinateNearInfinityStatement
import Definitions.hex_cf.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedPrincipalSeriesNoInvariantStatement
import Definitions.hex_2d.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationDilationStableRadialElementStatement
import Definitions.hex_34.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RadialElementDifferenceExistsStatement
import Definitions.hex_73.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferenceSpanLeStableSubspaceStatement
import Definitions.hex_09.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslateDifferenceMemSpanStatement
import Definitions.hex_ff.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DilationDifferenceMemSpanStatement
import Definitions.hex_0a.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalSeriesIrreducibleUnram
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PrinTwo
open GlobalTheory GlobalTheory.PrinTwo GlobalTheory.PrinTwo.Irr
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.PrinTwo.Irr.unram_congr {μ : kˣ →* ℂˣ} (h : IsUnram μ) {a b : kˣ}
    (hab : valuation k (a : k) = valuation k (b : k)) : μ a = μ b := by sorry
