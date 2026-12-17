-- Prove2me | Theorems.hex_92.hex_d3.Thm_GlobalTheory_BadPt_TwoLagr_exists_basis_adapted_lattice_subspace
-- name    : GlobalTheory.BadPt.TwoLagr.exists_basis_adapted_lattice_subspace
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:44:52.440582+00:00
-- url     : https://prove2.me/theorems/92d3808c-7243-5b9f-8c4b-1ecb84a9b222
-- title:
--   Two Lagr: exists basis adapted lattice subspace
-- statement:
--   The Two Lagr construction uses the exists basis adapted lattice subspace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedLatticeLagrangianSymplectic.lean#L86-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedLatticeLagrangianSymplectic.lean#L86-L129

import Mathlib
import Definitions.hex_b4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLatticesComplete
import Definitions.hex_6a.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedLatticeLagrangianSymplectic
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_01.hex_e8.Thm_GlobalTheory_TateSeq_exists_basis_adapted_lattice_subspace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.BadPt
open GlobalTheory.BadPt.TwoLagr
open Module
variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {K : Type} [Field K] [Algebra R K]
  [IsFractionRing R K] {H : Type*} [AddCommGroup H] [Module K H] [Module R H] [IsScalarTower R K H]
  [Module.Finite K H] {β : LinearMap.BilinForm K H}
omit [Module.Finite K H]

theorem GlobalTheory.BadPt.TwoLagr.exists_basis_adapted_lattice_subspace (F : Submodule K H) {Λ : Submodule R H} (hΛ : Λ.FG)
    (hsp : Submodule.span K (Λ : Set H) = ⊤) :
    ∃ (a c : ℕ) (e : Basis (Fin a ⊕ Fin c) K H), Λ = Submodule.span R (Set.range e) ∧
      F = Submodule.span K (Set.range fun i => e (Sum.inl i)) := by sorry
