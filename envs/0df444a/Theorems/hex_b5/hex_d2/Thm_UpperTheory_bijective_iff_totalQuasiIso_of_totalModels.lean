-- Prove2me | Theorems.hex_b5.hex_d2.Thm_UpperTheory_bijective_iff_totalQuasiIso_of_totalModels
-- name    : UpperTheory.bijective_iff_totalQuasiIso_of_totalModels
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:46:47.812774+00:00
-- url     : https://prove2.me/theorems/b5d2080b-b972-51a5-987d-64a32cfe92fe
-- title:
--   Upper Theory: bijective iff total Quasi Iso of total Models
-- statement:
--   The Upper Theory construction uses the bijective iff total Quasi Iso of total Models property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/BijectiveIffTotalQuasiIsoOfTotalModels.lean#L80-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/BijectiveIffTotalQuasiIsoOfTotalModels.lean#L80-L136

import Mathlib
import Definitions.hex_5b.hex_30.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_FaceRes
import Definitions.hex_e4.hex_02.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_BijectiveIffTotalQuasiIsoOfTotalModels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut UpperTheory.Et.Prd
open UpperTheory.DegreeAdditivity

theorem UpperTheory.bijective_iff_totalQuasiIso_of_totalModels :
    ∀ (C C' : DC) (Φ : C.Hom C'), C.Ok → C'.Ok → Φ.Ok → ∀ (H H' : ℤ → Type 1) [∀ n, AddCommGroup (H n)] [∀ n, AddCommGroup (H' n)] (rel : ∀ n, C.Tot → H n → Prop) (rel' : ∀ n, C'.Tot → H' n → Prop) (F : ∀ n, H n → H' n),
    (∀ n, TModel C n (rel n)) → (∀ n, TModel C' n (rel' n)) → (∀ n x a, rel n x a → rel' n (Φ.tot x) (F n a)) → ((∀ n, Function.Bijective (F n)) ↔ Φ.TotEx) := by sorry
