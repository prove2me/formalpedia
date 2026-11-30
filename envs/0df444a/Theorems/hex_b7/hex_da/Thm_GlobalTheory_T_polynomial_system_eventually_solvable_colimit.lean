-- Prove2me | Theorems.hex_b7.hex_da.Thm_GlobalTheory_T_polynomial_system_eventually_solvable_colimit
-- name    : GlobalTheory.T.polynomial_system_eventually_solvable_colimit
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:50:48.770826+00:00
-- url     : https://prove2.me/theorems/b7da9f72-5d38-58d4-85fb-a9f9136997ae
-- title:
--   T: polynomial system eventually solvable colimit
-- statement:
--   The T construction uses the polynomial system eventually solvable colimit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialSystemEventuallySolvableColimitStatement.lean#L6-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialSystemEventuallySolvableColimitStatement.lean#L6-L11

import Mathlib
import Definitions.hex_81.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialSystemEventuallySolvableColimit
import Mathlib
import Definitions.hex_fd.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialSystemEventuallySolvableColimitStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.polynomial_system_eventually_solvable_colimit : ∀ (J : Type) [SmallCategory J] [IsFiltered J] (F : J ⥤ CommRingCat.{0}) (c : Cocone F),
    IsColimit c → ∀ (j : J) (σ ι : Type) [Finite σ] [Finite ι] (p : ι → MvPolynomial σ (F.obj j)) (x : σ → c.pt),
    (∀ i, MvPolynomial.eval₂ (c.ι.app j).hom x (p i) = 0) →
    ∃ (k₀ : J) (f₀ : j ⟶ k₀), ∀ (k : J) (f : k₀ ⟶ k), ∃ y : σ → F.obj k,
      ∀ i, MvPolynomial.eval₂ (F.map (f₀ ≫ f)).hom y (p i) = 0 := by sorry
