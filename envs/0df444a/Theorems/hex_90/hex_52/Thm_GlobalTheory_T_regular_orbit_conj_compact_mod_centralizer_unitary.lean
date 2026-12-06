-- Prove2me | Theorems.hex_90.hex_52.Thm_GlobalTheory_T_regular_orbit_conj_compact_mod_centralizer_unitary
-- name    : GlobalTheory.T.regular_orbit_conj_compact_mod_centralizer_unitary
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T13:49:04.84619+00:00
-- url     : https://prove2.me/theorems/9052f93f-5465-5707-b63b-ef75576e7db8
-- title:
--   T: regular orbit conj compact mod centralizer unitary
-- statement:
--   The T construction uses the regular orbit conj compact mod centralizer unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RegularOrbitConjCompactModCentralizerUnitaryStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RegularOrbitConjCompactModCentralizerUnitaryStatement.lean#L9-L10

import Mathlib
import Definitions.hex_65.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularOrbitConjCompactModCentralizerUnitary
import Mathlib
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_fd.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOfSubsetCpt
import Definitions.hex_33.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularOrbitConjCompactModCentralizerUnitaryStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical TensorProduct Pointwise
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.regular_orbit_conj_compact_mod_centralizer_unitary : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Unr E → ∀ (n : ℕ) (w : Pl E) (y : UL n w), y.1.val.charpoly.Separable → ∀ C : Set (UL n w), IsCompact C → ∃ Ω : Set (UL n w), IsCompact Ω ∧ ∀ g : UL n w, g⁻¹ * y * g ∈ C → ∃ t ∈ twCent (MonoidHom.id (UL n w)) y, ∃ ω ∈ Ω, g = t * ω := by sorry
