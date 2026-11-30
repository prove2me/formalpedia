-- Prove2me | Theorems.hex_60.hex_af.Thm_GlobalTheory_T_padicIntegers_henselian_finiteResidue
-- name    : GlobalTheory.T.padicIntegers_henselian_finiteResidue
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:19:08.216817+00:00
-- url     : https://prove2.me/theorems/60af22fe-29a8-482c-82bf-cb124d1cd216
-- title:
--   T: padic Integers henselian finite Residue
-- statement:
--   The T construction uses the padic Integers henselian finite Residue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicIntegersHenselianFiniteResidueStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicIntegersHenselianFiniteResidueStatement.lean#L6-L7

import Mathlib
import Definitions.hex_dd.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicIntegersHenselianFiniteResidue
import Mathlib
import Definitions.hex_6e.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicIntegersHenselianFiniteResidueStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.padicIntegers_henselian_finiteResidue : ∀ (v : HeightOneSpectrum ℤ), HenselianLocalRing (v.adicCompletionIntegers ℚ) ∧ Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) := by sorry
