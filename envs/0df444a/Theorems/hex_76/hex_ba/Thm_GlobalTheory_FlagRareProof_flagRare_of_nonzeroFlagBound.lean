-- Prove2me | Theorems.hex_76.hex_ba.Thm_GlobalTheory_FlagRareProof_flagRare_of_nonzeroFlagBound
-- name    : GlobalTheory.FlagRareProof.flagRare_of_nonzeroFlagBound
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:52:06.116172+00:00
-- url     : https://prove2.me/theorems/76bac458-0472-493a-841e-508c2b54fc41
-- title:
--   Flag Rare Proof: flag Rare of nonzero Flag Bound
-- statement:
--   The Flag Rare Proof construction uses the flag Rare of nonzero Flag Bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FlagRareOfNonzeroFlagBound.lean#L10-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FlagRareOfNonzeroFlagBound.lean#L10-L33

import Mathlib
import Definitions.hex_31.hex_51.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_RareFlags
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalLatticeFiltrationSizeProperties
import Definitions.hex_7b.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagRareOfNonzeroFlagBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S GlobalTheory.Count
open GlobalTheory GlobalTheory.FlagRareProof

theorem GlobalTheory.FlagRareProof.flagRare_of_nonzeroFlagBound : GlobalTheory.FlagMeas.NonzeroFlagBound → GlobalTheory.IndefiniteRowSideFullHecke.RareFlags.FlagRare := by sorry
