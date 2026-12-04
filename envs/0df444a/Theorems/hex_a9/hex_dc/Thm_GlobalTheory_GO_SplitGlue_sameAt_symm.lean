-- Prove2me | Theorems.hex_a9.hex_dc.Thm_GlobalTheory_GO_SplitGlue_sameAt_symm
-- name    : GlobalTheory.GO.SplitGlue.sameAt_symm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:53:43.951331+00:00
-- url     : https://prove2.me/theorems/a9dc4654-aeff-55ef-aa65-4f9eddc9b5c3
-- title:
--   Split Glue: same At symm
-- statement:
--   The Split Glue construction uses the same At symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsUnimodularLatticeLocalMatch.lean#L61-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsUnimodularLatticeLocalMatch.lean#L61-L64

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
omit [NumberField E] [StarRing E]

theorem GlobalTheory.GO.SplitGlue.sameAt_symm {Q : HeightOneSpectrum (𝓞 E)} {N N' : Submodule (𝓞 E) (Sp E n)} (h : SameAt Q N N') :
    SameAt Q N' N := by sorry
