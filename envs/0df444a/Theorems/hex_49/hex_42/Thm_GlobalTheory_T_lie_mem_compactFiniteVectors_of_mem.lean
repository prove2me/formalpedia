-- Prove2me | Theorems.hex_49.hex_42.Thm_GlobalTheory_T_lie_mem_compactFiniteVectors_of_mem
-- name    : GlobalTheory.T.lie_mem_compactFiniteVectors_of_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:31:00.725151+00:00
-- url     : https://prove2.me/theorems/4942a87d-6327-5aba-a4c3-eb37e8132fc6
-- title:
--   T: lie mem compact Finite Vectors of mem
-- statement:
--   The T construction uses the lie mem compact Finite Vectors of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LieMemCompactFiniteVectorsOfMemStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LieMemCompactFiniteVectorsOfMemStatement.lean#L9-L10

import Mathlib
import Definitions.hex_2e.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LieMemCompactFiniteVectorsOfMem
import Mathlib
import Definitions.hex_db.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DiscreteSpectrumResidual_69dbccb7d227a5be
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_b5.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LieMemCompactFiniteVectorsOfMemStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.lie_mem_compactFiniteVectors_of_mem : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] {N : ℕ} (X : Lie E N) (φ : Sm E N), φ ∈ finVec (cptRep E N) → lie E N X φ ∈ finVec (cptRep E N) := by sorry
