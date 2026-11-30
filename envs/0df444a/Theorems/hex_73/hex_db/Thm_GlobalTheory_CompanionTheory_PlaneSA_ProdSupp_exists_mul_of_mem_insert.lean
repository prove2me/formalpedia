-- Prove2me | Theorems.hex_73.hex_db.Thm_GlobalTheory_CompanionTheory_PlaneSA_ProdSupp_exists_mul_of_mem_insert
-- name    : GlobalTheory.CompanionTheory.PlaneSA.ProdSupp.exists_mul_of_mem_insert
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:06:45.893512+00:00
-- url     : https://prove2.me/theorems/73db336f-9249-51dc-ab87-bc45dc9164c6
-- title:
--   Prod Supp: exists mul of mem insert
-- statement:
--   The Prod Supp construction uses the exists mul of mem insert property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SupportProductOverPlaces.lean#L59-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SupportProductOverPlaces.lean#L59-L72

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_77.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SupportProductOverPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology
open scoped TensorProduct Quaternion
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.ProdSupp
variable {F : Type} [Field F] [NumberField F] {d β : F}

theorem GlobalTheory.CompanionTheory.PlaneSA.ProdSupp.exists_mul_of_mem_insert {u : Pl F} {T : Set (Pl F)} {g : Q d β (AF F)}
    (hg : g ∈ SuppAt d β (insert u T)) :
    ∃ g' ∈ SuppAt d β T, ∃ h ∈ SuppAt d β {u}, g = g' * h := by sorry
