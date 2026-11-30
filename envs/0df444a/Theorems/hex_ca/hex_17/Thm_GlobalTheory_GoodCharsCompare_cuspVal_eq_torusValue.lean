-- Prove2me | Theorems.hex_ca.hex_17.Thm_GlobalTheory_GoodCharsCompare_cuspVal_eq_torusValue
-- name    : GlobalTheory.GoodCharsCompare.cuspVal_eq_torusValue
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:49:53.726598+00:00
-- url     : https://prove2.me/theorems/ca17af72-2d16-5d5f-877a-26ffa1cc1c1f
-- title:
--   Good Chars Compare: cusp Val eq torus Value
-- statement:
--   The Good Chars Compare construction uses the cusp Val eq torus Value property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusOrbitDegreeOverPrimeFieldFbar.lean#L393-L439
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusOrbitDegreeOverPrimeFieldFbar.lean#L393-L439

import Mathlib
import Definitions.hex_5f.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspValueComparison
import Definitions.hex_d0.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TameCharacterTorusValues
import Definitions.hex_21.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusOrbitDegreeOverPrimeFieldFbar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodCharsCompare
open Polynomial Formalism.CyclotomicNorms GlobalTheory.IndefiniteRowSideFullHecke.CuspValueComparison GlobalTheory.IndefiniteRowSideFullHecke.TameCharacterTorusValues
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GoodCharsCompare.cuspVal_eq_torusValue (ω : Fbar g →*₀ ℂ) {ι : Type} [Fintype ι] [DecidableEq ι] (hd : 0 < Fintype.card ι)
    (M : Matrix ι ι (ZMod g)) {x y : Fbar g} (hx : x ^ (g ^ Fintype.card ι - 1) = 1)
    (h : minpoly (ZMod g) M = minpoly (ZMod g) y) {m : ℕ} (hm : ω y = rootC (g ^ Fintype.card ι - 1) ^ m) :
    cuspVal ω x M = torusValue g (Fintype.card ι) (dg y) (ω x) m := by sorry
