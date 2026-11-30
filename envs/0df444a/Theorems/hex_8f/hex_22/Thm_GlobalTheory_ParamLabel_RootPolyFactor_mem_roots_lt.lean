-- Prove2me | Theorems.hex_8f.hex_22.Thm_GlobalTheory_ParamLabel_RootPolyFactor_mem_roots_lt
-- name    : GlobalTheory.ParamLabel.RootPolyFactor.mem_roots_lt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:26:26.663888+00:00
-- url     : https://prove2.me/theorems/8f2288be-f9ea-5e61-ac10-6fc634f5b206
-- title:
--   Root Poly Factor: mem roots lt
-- statement:
--   The Root Poly Factor construction uses the mem roots lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusOrbitRootPolynomialFactorization.lean#L46-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusOrbitRootPolynomialFactorization.lean#L46-L50

import Mathlib
import Definitions.hex_6a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabelsCharOne
import Definitions.hex_62.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalCharacterFormula
import Definitions.hex_08.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusOrbitRootPolynomialFactorization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters GlobalTheory.ParamLabel
open GlobalTheory GlobalTheory.ParamLabel GlobalTheory.ParamLabel.RootPolyFactor
open GlobalTheory.GoodCharsCompare

theorem GlobalTheory.ParamLabel.RootPolyFactor.mem_roots_lt {p : ℕ} [Fact p.Prime] {y z : Fbar p} :
    z ∈ Formalism.CyclotomicNorms.rootsBar (minpoly (ZMod p) y) ↔ ∃ i < dg y, y ^ p ^ i = z := by sorry
