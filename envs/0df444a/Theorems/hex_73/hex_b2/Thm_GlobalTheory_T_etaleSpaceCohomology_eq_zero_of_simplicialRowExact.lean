-- Prove2me | Theorems.hex_73.hex_b2.Thm_GlobalTheory_T_etaleSpaceCohomology_eq_zero_of_simplicialRowExact
-- name    : GlobalTheory.T.etaleSpaceCohomology_eq_zero_of_simplicialRowExact
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T23:45:07.604643+00:00
-- url     : https://prove2.me/theorems/73b292bf-4a52-5a96-8cdd-7efcd9f1cc16
-- title:
--   T: etale Space Cohomology eq zero of simplicial Row Exact
-- statement:
--   The T construction uses the etale Space Cohomology eq zero of simplicial Row Exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleSpaceCohomologyEqZeroOfSimplicialRowExactStatement.lean#L8-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleSpaceCohomologyEqZeroOfSimplicialRowExactStatement.lean#L8-L11

import Mathlib
import Definitions.hex_2b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSpaceCohomologyEqZeroOfSimplicialRowExact
import Mathlib
import Definitions.hex_39.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentVarUnit
import Definitions.hex_a1.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentMapIsIntegral
import Definitions.hex_b8.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSpaceCohomologyEqZeroOfSimplicialRowExactStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite Simplicial GlobalTheory.EtC GlobalTheory.EtC.GmStep
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.etaleSpaceCohomology_eq_zero_of_simplicialRowExact : ∀ (R : Type) [CommRing R] (F : Shv R) (E : Spc) (P : PSh) (g : disc.obj P ⟶ E), IsIso (g.app (op ⦋0⦌)) →
  ∀ (n : ℕ) (x : H R E F n), pull R g F n x = 0 →
  (∀ p : ℕ, p + 1 ≤ n → RowExact R E F ((n : ℤ) - ((p + 1 : ℕ) : ℤ)) p) → x = 0 := by sorry
