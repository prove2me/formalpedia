-- Prove2me | Theorems.hex_64.hex_55.Thm_GlobalTheory_CompanionTheory_HeckeAvg_hecke_eq_average
-- name    : GlobalTheory.CompanionTheory.HeckeAvg.hecke_eq_average
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:32:39.721412+00:00
-- url     : https://prove2.me/theorems/64553d99-d788-5db8-a6de-bb85ced73b25
-- title:
--   Hecke Avg: hecke eq average
-- statement:
--   The Hecke Avg construction uses the hecke eq average property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeckeOperatorCosetSum.lean#L10-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeckeOperatorCosetSum.lean#L10-L33

import Mathlib
import Definitions.hex_fd.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_StrictDominanceCasselman_IsStrictlyDominant
import Definitions.hex_fc.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactFixedVectorProjectionStatement
import Definitions.hex_70.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FixedVectorZeroOfDualStatement
import Definitions.hex_62.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeOperatorCosetSum
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel PositivityTheory.Lbc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckeAvg

theorem GlobalTheory.CompanionTheory.HeckeAvg.hecke_eq_average : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (N : ℕ) (J : Subgroup (GL (Fin N) k)), IsCompact (J : Set (GL (Fin N) k)) → ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V), IsSmooth π → ∀ (g : GL (Fin N) k) (T : Module.End ℂ (fixed π J)), IsHeckeOp π J g T → ∀ (r : ℕ) (x : Fin r → GL (Fin N) k), 0 < r → (∀ i, x i ∈ J) → (∀ y ∈ J, ∃! i, (x i)⁻¹ * y ∈ J ⊓ J.map (MulAut.conj g).toMonoidHom) → ∀ v : fixed π J, ((T v : fixed π J) : V) = ((r : ℂ)⁻¹) • ∑ i, π (x i * g) (v : V) := by sorry
