-- Prove2me | Theorems.hex_6c.hex_91.Thm_GlobalTheory_CompanionTheory_DerExhaust_conj_entry_mem
-- name    : GlobalTheory.CompanionTheory.DerExhaust.conj_entry_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:38:04.135477+00:00
-- url     : https://prove2.me/theorems/6c911720-c51d-5d05-818e-2489671768be
-- title:
--   Der Exhaust: conj entry mem
-- statement:
--   The Der Exhaust construction uses the conj entry mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnipotentFiniteSetCompactSubgroup.lean#L96-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnipotentFiniteSetCompactSubgroup.lean#L96-L121

import Mathlib
import Definitions.hex_85.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipotentDerivatives_DerUnipLeUnipB
import Definitions.hex_1f.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentFiniteSetCompactSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir ValuativeRel
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DerExhaust
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.DerExhaust.conj_entry_mem {N : ℕ} (y : kˣ) (hy : (y : k) ∈ 𝒪[k]) {u : GL (Fin N) k}
    (hu : u ∈ unipB k (Fin N)) (hyu : ∀ i j, (y : k) * (u : Matrix (Fin N) (Fin N) k) i j ∈ 𝒪[k])
    (i j : Fin N) :
    (((diagT k (Fin N) (fun l : Fin N => y ^ (l : ℕ)))⁻¹ * u *
      diagT k (Fin N) (fun l : Fin N => y ^ (l : ℕ)) : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) i j
      ∈ 𝒪[k] := by sorry
