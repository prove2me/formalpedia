-- Prove2me | Theorems.hex_a3.hex_57.Thm_GlobalTheory_RowLev_LevelIdem_spec_of_eps
-- name    : GlobalTheory.RowLev.LevelIdem.spec_of_eps
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:40:48.061123+00:00
-- url     : https://prove2.me/theorems/a3576837-6e74-5d7e-9ffe-dfa65c9433d1
-- title:
--   Level Idem: spec of eps
-- statement:
--   The Level Idem construction uses the spec of eps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitriSubOnePow.lean#L27-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitriSubOnePow.lean#L27-L40

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_36.hex_94.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsCharIdemOfIsSeries
import Definitions.hex_98.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubgroupCharacterIdempotentProperties
import Definitions.hex_ec.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitriSubOnePow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S Formalism.BasicNotions Formalism.MainNotions.ArithmeticCylinders GlobalTheory.RowLev NumberField IsDedekindDomain Matrix
open scoped InnerProductSpace ComplexOrder TensorProduct Classical
open GlobalTheory GlobalTheory.RowLev GlobalTheory.RowLev.LevelIdem
open GlobalTheory.BadShare GlobalTheory.BadShare.Basic
variable {g : ℕ} [Fact g.Prime] {N : ℕ}

theorem GlobalTheory.RowLev.LevelIdem.spec_of_eps (L : Lev g N) (χ : GG g N → ℂ) (hp : IsProj (eps L.Mem χ)) (a : MonoidAlgebra ℂ (GG g N))
    (ha : ∀ x, a.coeff x = eps L.Mem χ x) :
    a * a = a ∧ IsSA a ∧ ∀ q, a.coeff q ≠ 0 → ((q : Matrix (Fin N) (Fin N) (ZMod g)) - 1) ^ N = 0 := by sorry
