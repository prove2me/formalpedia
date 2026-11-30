-- Prove2me | Theorems.hex_66.hex_44.Thm_GlobalTheory_GoodDepth_ConjPkg_monDeg_le
-- name    : GlobalTheory.GoodDepth.ConjPkg.monDeg_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:50:01.639911+00:00
-- url     : https://prove2.me/theorems/6644b935-1eeb-5131-8fdc-d3b6574694c5
-- title:
--   Conj Pkg: mon Deg le
-- statement:
--   The Conj Pkg construction uses the mon Deg le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ComplexConjFrobeniusDepthContentBoundProof.lean#L145-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ComplexConjFrobeniusDepthContentBoundProof.lean#L145-L149

import Mathlib
import Definitions.hex_36.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Jets_DepthNumbersThresholdEq
import Definitions.hex_09.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_OddLevelBlockBoundAttainedStatement
import Definitions.hex_c4.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CharacterBlocksAttainBound
import Definitions.hex_0e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_MonomialBlockSupplyBothTypingsStatement
import Definitions.hex_c6.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ComplexConjFrobeniusDepthContentBoundProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.UnitaryBoundIntegral
open scoped BigOperators
open GlobalTheory GlobalTheory.GoodDepth GlobalTheory.GoodDepth.ConjPkg

theorem GlobalTheory.GoodDepth.ConjPkg.monDeg_le (N N' : ℕ) (e : ℕ → ℕ) : (monDeg N N' e : ℝ) ≤ ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * e k := by sorry
