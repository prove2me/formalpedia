-- Prove2me | Theorems.hex_5d.hex_1c.Thm_GlobalTheory_GO_SplitGlue_conjP_conjP
-- name    : GlobalTheory.GO.SplitGlue.conjP_conjP
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:58:39.924156+00:00
-- url     : https://prove2.me/theorems/5d1c97c8-3dce-5b6d-a871-2c6aa4bdb8a1
-- title:
--   Split Glue: conj P conj P
-- statement:
--   The Split Glue construction uses the conj P conj P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsUnimodularLatticeLocalMatch.lean#L76-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsUnimodularLatticeLocalMatch.lean#L76-L78

import Mathlib
import Definitions.hex_f4.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GlobSpecOfExists
import Definitions.hex_54.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsUnimodularLatticeLocalMatch
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.GO
open GlobalTheory GlobalTheory.GO GlobalTheory.GO.SplitGlue
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}

theorem GlobalTheory.GO.SplitGlue.conjP_conjP (P : HeightOneSpectrum (𝓞 E)) : conjPrime₂ (conjPrime₂ P) = P := by sorry
