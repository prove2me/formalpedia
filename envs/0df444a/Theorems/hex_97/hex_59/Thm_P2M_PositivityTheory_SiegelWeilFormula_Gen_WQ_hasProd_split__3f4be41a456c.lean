-- Prove2me | Theorems.hex_97.hex_59.Thm_P2M_PositivityTheory_SiegelWeilFormula_Gen_WQ_hasProd_split__3f4be41a456c
-- name    : P2M_PositivityTheory_SiegelWeilFormula_Gen_WQ_hasProd_split__3f4be41a456c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T16:53:33.669952+00:00
-- url     : https://prove2.me/theorems/9759d2f5-e93c-5ce7-9276-f0d3aa64c14c
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Gen WQ has Prod split  3f4be41a456c: P2 M Positivity Theory Siegel Weil Formula Gen WQ has Prod split  3f4be41a456c
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Gen WQ has Prod split  3f4be41a456c construction uses the P2 M Positivity Theory Siegel Weil Formula Gen WQ has Prod split  3f4be41a456c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WhittakerEqualRank/UnrXDifferentiable.lean#L46-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WhittakerEqualRank/UnrXDifferentiable.lean#L46-L48

import Definitions.hex_e6.hex_6f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhitGenLowOf
import Definitions.hex_0f.hex_fe.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerGlobalFactors_ExistsFinsetOfCofinite
import Definitions.hex_e0.hex_a7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerEqualRank_UnrXDifferentiable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Gen PositivityTheory.SiegelWeilFormula.Gen.WQ
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory Filter PositivityTheory.SiegelWeilFormula.Gen.W
open scoped Topology Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_PositivityTheory_SiegelWeilFormula_Gen_WQ_hasProd_split__3f4be41a456c {α : Type} (f : α → ℂ) (S : Finset α) (D : ℂ)
    (h : HasProd (fun v : {v // v ∉ S} => f v) D) : HasProd f ((∏ v ∈ S, f v) * D) := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«Gen».«WQ».«hasProd_split'» := P2M_PositivityTheory_SiegelWeilFormula_Gen_WQ_hasProd_split__3f4be41a456c
