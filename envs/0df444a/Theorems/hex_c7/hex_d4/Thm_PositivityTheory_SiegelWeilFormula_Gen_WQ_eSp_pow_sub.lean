-- Prove2me | Theorems.hex_c7.hex_d4.Thm_PositivityTheory_SiegelWeilFormula_Gen_WQ_eSp_pow_sub
-- name    : PositivityTheory.SiegelWeilFormula.Gen.WQ.eSp_pow_sub
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T16:53:43.863819+00:00
-- url     : https://prove2.me/theorems/c7d4e120-6eed-53df-b725-0289fac7cda3
-- title:
--   WQ: e Sp pow sub
-- statement:
--   The WQ construction uses the e Sp pow sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WhittakerEqualRank/UnrXDifferentiable.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WhittakerEqualRank/UnrXDifferentiable.lean#L29-L33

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

theorem PositivityTheory.SiegelWeilFormula.Gen.WQ.eSp_pow_sub (v : HeightOneSpectrum (𝓞 F)) (N i : ℕ) (hi : i ≤ N) :
    eSp E v ^ (N + i) = eSp E v ^ (((N - i : ℕ) : ℤ)) := by sorry
