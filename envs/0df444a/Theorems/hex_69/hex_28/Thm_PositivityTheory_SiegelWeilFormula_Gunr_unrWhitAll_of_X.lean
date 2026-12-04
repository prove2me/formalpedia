-- Prove2me | Theorems.hex_69.hex_28.Thm_PositivityTheory_SiegelWeilFormula_Gunr_unrWhitAll_of_X
-- name    : PositivityTheory.SiegelWeilFormula.Gunr.unrWhitAll_of_X
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T17:00:03.112272+00:00
-- url     : https://prove2.me/theorems/6928f8c0-779b-5860-9fe4-76663f8f06ad
-- title:
--   Gunr: unr Whit All of X
-- statement:
--   The Gunr construction uses the unr Whit All of X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/UnramifiedWhittaker/Assemble.lean#L28-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/UnramifiedWhittaker/Assemble.lean#L28-L34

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

theorem PositivityTheory.SiegelWeilFormula.Gunr.unrWhitAll_of_X (h : UnrWhitX) : UnrWhitAll := by sorry
