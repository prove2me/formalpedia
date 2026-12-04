-- Prove2me | Theorems.hex_b7.hex_40.Thm_P2M_GlobalTheory_PsCo_Pc3_hasTrace_add__88af55f98fe4
-- name    : P2M_GlobalTheory_PsCo_Pc3_hasTrace_add__88af55f98fe4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:57:56.019557+00:00
-- url     : https://prove2.me/theorems/b740af99-593a-58c2-a9bd-0ebcb29d9d54
-- title:
--   P2 M Global Theory Ps Co Pc3 has Trace add  88af55f98fe4: P2 M Global Theory Ps Co Pc3 has Trace add  88af55f98fe4
-- statement:
--   The P2 M Global Theory Ps Co Pc3 has Trace add  88af55f98fe4 construction uses the P2 M Global Theory Ps Co Pc3 has Trace add  88af55f98fe4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasTraceSmul.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasTraceSmul.lean#L19-L21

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

theorem P2M_GlobalTheory_PsCo_Pc3_hasTrace_add__88af55f98fe4 {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    {S T : U →L[ℂ] U} {a b : ℂ} (hS : HasTrace S a) (hT : HasTrace T b) : HasTrace (S + T) (a + b) := by sorry

alias «GlobalTheory».«PsCo».«Pc3».«hasTrace_add'» := P2M_GlobalTheory_PsCo_Pc3_hasTrace_add__88af55f98fe4
