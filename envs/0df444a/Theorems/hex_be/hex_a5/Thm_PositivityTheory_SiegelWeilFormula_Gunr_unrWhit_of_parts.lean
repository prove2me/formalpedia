-- Prove2me | Theorems.hex_be.hex_a5.Thm_PositivityTheory_SiegelWeilFormula_Gunr_unrWhit_of_parts
-- name    : PositivityTheory.SiegelWeilFormula.Gunr.unrWhit_of_parts
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T16:58:57.078969+00:00
-- url     : https://prove2.me/theorems/bea534b7-ab1d-57ab-976a-f455e2098e3d
-- title:
--   Gunr: unr Whit of parts
-- statement:
--   The Gunr construction uses the unr Whit of parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/UnramifiedWhittaker/Assemble.lean#L41-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/UnramifiedWhittaker/Assemble.lean#L41-L41

import Definitions.hex_8d.hex_63.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_TraceDual
import Definitions.hex_62.hex_9f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_Assemble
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
variable {F : Type} [Field F] [NumberField F]
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen Filter
open scoped TensorProduct

theorem PositivityTheory.SiegelWeilFormula.Gunr.unrWhit_of_parts (hC : LocC) (hA : AlmostGood) : UnrWhit := by sorry
