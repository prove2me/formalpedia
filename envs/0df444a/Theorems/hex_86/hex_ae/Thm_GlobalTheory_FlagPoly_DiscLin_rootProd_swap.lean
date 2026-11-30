-- Prove2me | Theorems.hex_86.hex_ae.Thm_GlobalTheory_FlagPoly_DiscLin_rootProd_swap
-- name    : GlobalTheory.FlagPoly.DiscLin.rootProd_swap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:34:40.73323+00:00
-- url     : https://prove2.me/theorems/86ae84f7-8b75-4f0d-a224-c418b33c0f8c
-- title:
--   Disc Lin: root Prod swap
-- statement:
--   The Disc Lin construction uses the root Prod swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AntisymmetricDiscriminantInvariant.lean#L18-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AntisymmetricDiscriminantInvariant.lean#L18-L26

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_d9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntisymmetricDiscriminantInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory GlobalTheory.FlagPoly GlobalTheory.FlagPoly.DiscLin

theorem GlobalTheory.FlagPoly.DiscLin.rootProd_swap {R : Type*} [CommRing R] {N : ℕ} (v : Fin N → R) (a b : Fin N) (hab : a ≠ b) :
    (∏ c : Fin N, ∏ d : Fin N, if c < d then v (Equiv.swap a b c) - v (Equiv.swap a b d) else 1) =
      -(∏ c : Fin N, ∏ d : Fin N, if c < d then v c - v d else 1) := by sorry
