-- Prove2me | Theorems.hex_8e.hex_29.Thm_GlobalTheory_CompanionTheory_Ar_Flat_exists_basis_split_of_exact_of_fg_valuationRing
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.exists_basis_split_of_exact_of_fg_valuationRing
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:08:52.461819+00:00
-- url     : https://prove2.me/theorems/8e29d555-d939-44ae-90be-7cf53d6cb31e
-- title:
--   Flat: exists basis split of exact of fg valuation Ring
-- statement:
--   The Flat construction uses the exists basis split of exact of fg valuation Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/LocalRingModTEmbedsStrictHenselian.lean#L5-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/LocalRingModTEmbedsStrictHenselian.lean#L5-L148

import Mathlib
import Definitions.hex_dc.hex_10.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocalRingModTEmbedsStrictHenselian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat

theorem GlobalTheory.CompanionTheory.Ar.Flat.exists_basis_split_of_exact_of_fg_valuationRing :
    ∀ (V C A W B : Type) [CommRing V] [IsDomain V] [ValuationRing V] [Field C] [Algebra V C]
      [IsFractionRing V C] [AddCommGroup A] [Module C A] [Module V A] [IsScalarTower V C A]
      [AddCommGroup W] [Module C W] [Module V W] [IsScalarTower V C W] [AddCommGroup B]
      [Module C B] [Module V B] [IsScalarTower V C B] (b : A →ₗ[C] W) (al : W →ₗ[C] B),
      Function.Injective b → Function.Exact b al → ∀ (T : Submodule V W), T.FG →
      ∃ (p q : ℕ) (w : Fin p → A) (t : Fin q → W), LinearIndependent C w ∧
        Submodule.span V (Set.range w) = T.comap (b.restrictScalars V) ∧
        LinearIndependent C (fun j => al (t j)) ∧
        Submodule.span V (Set.range fun j => al (t j)) = T.map (al.restrictScalars V) ∧
        LinearIndependent C (Sum.elim (fun i => b (w i)) t) ∧
        Submodule.span V (Set.range (Sum.elim (fun i => b (w i)) t)) = T := by sorry
