-- Prove2me | Theorems.hex_49.hex_7b.Thm_GlobalTheory_OpenPrinc_close_of_open
-- name    : GlobalTheory.OpenPrinc.close_of_open
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T09:29:52.417874+00:00
-- url     : https://prove2.me/theorems/497b80f2-8b93-58d4-bc2d-f66a5f32cba3
-- title:
--   Open Princ: close of open
-- statement:
--   The Open Princ construction uses the close of open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OpenCongruenceSubgroupPreservesPrincipalLattice.lean#L11-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OpenCongruenceSubgroupPreservesPrincipalLattice.lean#L11-L50

import Mathlib
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_3a.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepLevelContainsDeepCongruenceAtBadPrime
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_44.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNatMulIntegralAlt
import Definitions.hex_7a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OpenCongruenceSubgroupPreservesPrincipalLattice
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.OpenPrinc

theorem GlobalTheory.OpenPrinc.close_of_open {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {n : ℕ}
    (K : Set R) (hK : IsCompact K)
    (ht : Filter.Tendsto (fun k : ℕ => ((k.factorial : ℕ) : R)) Filter.atTop (nhds 0))
    (G U : Subgroup (GL (Fin n) R)) (hU : IsOpen {x : G | (x : GL (Fin n) R) ∈ U}) :
    ∃ M : ℕ, M ≠ 0 ∧ ∀ z ∈ G, ∀ A B : Matrix (Fin n) (Fin n) R, (∀ i j, A i j ∈ K) → (∀ i j, B i j ∈ K) →
      (z : Matrix (Fin n) (Fin n) R) = 1 + (M : R) • A →
      ((z⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) = 1 + (M : R) • B → z ∈ U := by sorry
