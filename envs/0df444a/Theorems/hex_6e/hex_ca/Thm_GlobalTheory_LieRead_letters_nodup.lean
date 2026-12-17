-- Prove2me | Theorems.hex_6e.hex_ca.Thm_GlobalTheory_LieRead_letters_nodup
-- name    : GlobalTheory.LieRead.letters_nodup
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:56:52.926477+00:00
-- url     : https://prove2.me/theorems/6ecac47d-516d-5a35-98e3-d42ccf361739
-- title:
--   Lie Read: letters nodup
-- statement:
--   The Lie Read construction uses the letters nodup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemistableLatticeRank.lean#L57-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemistableLatticeRank.lean#L57-L69

import Mathlib
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepIdeal
import Definitions.hex_60.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemistableLatticeRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.LieHt GlobalTheory.LieRead
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LieRead
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
  (Dw : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum H)

theorem GlobalTheory.LieRead.letters_nodup : (letters Dw).Nodup := by sorry
