-- Prove2me | Theorems.hex_ab.hex_25.Thm_GlobalTheory_GoodCharsCompare_finrank_eig
-- name    : GlobalTheory.GoodCharsCompare.finrank_eig
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:01:53.614134+00:00
-- url     : https://prove2.me/theorems/ab253b10-850e-47ed-b823-b4f06df94efe
-- title:
--   Good Chars Compare: finrank eig
-- statement:
--   The Good Chars Compare construction uses the finrank eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusOrbitDegreeOverPrimeFieldFbar.lean#L368-L391
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusOrbitDegreeOverPrimeFieldFbar.lean#L368-L391

import Mathlib
import Definitions.hex_5f.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspValueComparison
import Definitions.hex_d0.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TameCharacterTorusValues
import Definitions.hex_21.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusOrbitDegreeOverPrimeFieldFbar
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem GlobalTheory.GoodCharsCompare.finrank_eig {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι (ZMod g)) {y : Fbar g}
    (h : minpoly (ZMod g) M = minpoly (ZMod g) y) {k : ℕ} (hk : M.charpoly = minpoly (ZMod g) y ^ k)
    {z : Fbar g} (hz : z ∈ rootsBar (minpoly (ZMod g) y)) :
    Module.finrank (Fbar g) (Module.End.eigenspace (Matrix.toLin' (M.map (algebraMap (ZMod g) (Fbar g)))) z) = k := by sorry
