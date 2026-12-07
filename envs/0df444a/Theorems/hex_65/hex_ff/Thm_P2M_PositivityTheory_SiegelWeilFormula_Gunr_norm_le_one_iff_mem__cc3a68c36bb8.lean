-- Prove2me | Theorems.hex_65.hex_ff.Thm_P2M_PositivityTheory_SiegelWeilFormula_Gunr_norm_le_one_iff_mem__cc3a68c36bb8
-- name    : P2M_PositivityTheory_SiegelWeilFormula_Gunr_norm_le_one_iff_mem__cc3a68c36bb8
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:31:51.598977+00:00
-- url     : https://prove2.me/theorems/65ffc88e-66ce-51f6-a104-f116e6a2cfa2
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Gunr norm le one iff mem  cc3a68c36bb8: P2 M Positivity Theory Siegel Weil Formula Gunr norm le one iff mem  cc3a68c36bb8
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Gunr norm le one iff mem  cc3a68c36bb8 construction uses the P2 M Positivity Theory Siegel Weil Formula Gunr norm le one iff mem  cc3a68c36bb8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/UnramifiedWhittaker/NormLeOneIffMem.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/UnramifiedWhittaker/NormLeOneIffMem.lean#L12-L14

import Definitions.hex_45.hex_f4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_AlmostGoodOf
import Definitions.hex_db.hex_86.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_NormLeOneIffMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Gunr
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen Filter
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_PositivityTheory_SiegelWeilFormula_Gunr_norm_le_one_iff_mem__cc3a68c36bb8 (v : HeightOneSpectrum (𝓞 F)) (y : Fv F v) :
    ‖y‖ ≤ 1 ↔ y ∈ v.adicCompletionIntegers F := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«Gunr».«norm_le_one_iff_mem'» := P2M_PositivityTheory_SiegelWeilFormula_Gunr_norm_le_one_iff_mem__cc3a68c36bb8
