-- Prove2me | Theorems.hex_ca.hex_ce.Thm_GlobalTheory_Dieu_ColengthLemmas_eq_of_le_of_length_eq
-- name    : GlobalTheory.Dieu.ColengthLemmas.eq_of_le_of_length_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T02:20:44.209721+00:00
-- url     : https://prove2.me/theorems/cacee173-f789-5a82-9b4f-3f9c2de0d8f0
-- title:
--   Colength Lemmas: eq of le of length eq
-- statement:
--   The Colength Lemmas construction uses the eq of le of length eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittModuleLengthComposition.lean#L47-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittModuleLengthComposition.lean#L47-L71

import Mathlib
import Definitions.hex_37.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RedSurjective
import Definitions.hex_89.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerEqRangeOfRangeEqKer
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_25.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittModuleLengthComposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Dieu
open GlobalTheory GlobalTheory.Dieu GlobalTheory.Dieu.ColengthLemmas
variable {R : Type} [CommRing R]

theorem GlobalTheory.Dieu.ColengthLemmas.eq_of_le_of_length_eq {A : Type} [AddCommGroup A] [Module R A] (L L' : Submodule R A)
    (h : L ≤ L') (hl : Module.length R (A ⧸ L) = Module.length R (A ⧸ L'))
    (ht : Module.length R (A ⧸ L) ≠ ⊤) : L = L' := by sorry
