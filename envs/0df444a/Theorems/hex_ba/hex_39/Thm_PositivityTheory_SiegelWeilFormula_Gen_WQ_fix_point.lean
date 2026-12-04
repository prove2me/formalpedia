-- Prove2me | Theorems.hex_ba.hex_39.Thm_PositivityTheory_SiegelWeilFormula_Gen_WQ_fix_point
-- name    : PositivityTheory.SiegelWeilFormula.Gen.WQ.fix_point
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:54:59.693982+00:00
-- url     : https://prove2.me/theorems/ba395420-3e30-58dc-b4e9-625f700aa1d1
-- title:
--   WQ: fix point
-- statement:
--   The WQ construction uses the fix point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WhittakerEqualRank/UnrXDifferentiable.lean#L50-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WhittakerEqualRank/UnrXDifferentiable.lean#L50-L57

import Definitions.hex_e6.hex_6f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhitGenLowOf
import Definitions.hex_0f.hex_fe.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerGlobalFactors_ExistsFinsetOfCofinite
import Definitions.hex_e0.hex_a7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerEqualRank_UnrXDifferentiable
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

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

theorem PositivityTheory.SiegelWeilFormula.Gen.WQ.fix_point (Z H : ℂ → ℂ) (j : ℂ) (hZ : MeromorphicOn Z Set.univ) (hH : AnalyticAt ℂ H j)
    (he : ∀ᶠ s in 𝓝[≠] j, H s = Z s) :
    MeromorphicOn (Function.update Z j (H j)) Set.univ ∧ AnalyticAt ℂ (Function.update Z j (H j)) j ∧
      Function.update Z j (H j) j = H j ∧ ∀ s, s ≠ j → Function.update Z j (H j) s = Z s := by sorry
