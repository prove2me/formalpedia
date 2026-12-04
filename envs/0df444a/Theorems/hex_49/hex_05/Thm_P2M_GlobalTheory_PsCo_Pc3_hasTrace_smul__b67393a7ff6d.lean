-- Prove2me | Theorems.hex_49.hex_05.Thm_P2M_GlobalTheory_PsCo_Pc3_hasTrace_smul__b67393a7ff6d
-- name    : P2M_GlobalTheory_PsCo_Pc3_hasTrace_smul__b67393a7ff6d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:57:56.053349+00:00
-- url     : https://prove2.me/theorems/49055f6a-7c12-5cf2-8942-a7a5c3f0be4f
-- title:
--   P2 M Global Theory Ps Co Pc3 has Trace smul  b67393a7ff6d: P2 M Global Theory Ps Co Pc3 has Trace smul  b67393a7ff6d
-- statement:
--   The P2 M Global Theory Ps Co Pc3 has Trace smul  b67393a7ff6d construction uses the P2 M Global Theory Ps Co Pc3 has Trace smul  b67393a7ff6d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasTraceSmul.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasTraceSmul.lean#L23-L25

import Mathlib
import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_82.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteUnitaryLieAlgebraMemIffEntriesStatement
import Definitions.hex_48.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousExpGAndToMInv
import Definitions.hex_8b.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarRinvUJ
import Definitions.hex_f5.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTraceSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set GlobalTheory.Orb GlobalTheory.OpTrace GlobalTheory.AutomorphicL2Unitary
open Formalism.REAL (UJ KG toM toMK muK expG inG)
open GlobalTheory.PsCo.Pc1
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Pc3

theorem P2M_GlobalTheory_PsCo_Pc3_hasTrace_smul__b67393a7ff6d {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    {T : U →L[ℂ] U} {a : ℂ} (c : ℂ) (hT : HasTrace T a) : HasTrace (c • T) (c * a) := by sorry

alias «GlobalTheory».«PsCo».«Pc3».«hasTrace_smul'» := P2M_GlobalTheory_PsCo_Pc3_hasTrace_smul__b67393a7ff6d
