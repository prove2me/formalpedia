-- Prove2me | Theorems.hex_86.hex_44.Thm_GlobalTheory_T_exists_algebraicWeight_of_automorphic_definiteUnitary
-- name    : GlobalTheory.T.exists_algebraicWeight_of_automorphic_definiteUnitary
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T22:34:04.524816+00:00
-- url     : https://prove2.me/theorems/864459ad-4ef9-5a91-9a27-0c29acbdff29
-- title:
--   T: exists algebraic Weight of automorphic definite Unitary
-- statement:
--   The T construction uses the exists algebraic Weight of automorphic definite Unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsAlgebraicWeightOfAutomorphicDefiniteUnitarStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsAlgebraicWeightOfAutomorphicDefiniteUnitarStatement.lean#L6-L7

import Mathlib
import Definitions.hex_e7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAlgebraicWeightOfAutomorphicDefiniteUnitar
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_01.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAlgebraicWeightOfAutomorphicDefiniteUnitarStatement
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_algebraicWeight_of_automorphic_definiteUnitary : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ), 1 ≤ n → ∀ π : Submodule ℂ (UA E n → ℂ), IsAutRepU π → ∀ τ : E →+* ℂ, ∃ lam : Formalism.BasicNotions.DomWeight n, HasWeightAt π τ lam := by sorry
