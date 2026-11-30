-- Prove2me | Theorems.hex_51.hex_87.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatticeGoodness_KerBC_core
-- name    : GlobalTheory.CompanionTheory.Ar.Num.LatticeGoodness.KerBC.core
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:06:12.425268+00:00
-- url     : https://prove2.me/theorems/518722fc-4655-5db0-8ffa-fd5d4baa5e65
-- title:
--   Ker BC: core
-- statement:
--   The Ker BC construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/CharacterLatticeBaseChangeFree.lean#L119-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/CharacterLatticeBaseChangeFree.lean#L119-L202

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_5a.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocFreeMapMkQIff
import Definitions.hex_6f.hex_30.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeGoodBaseChangeStatement
import Definitions.hex_ae.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeBaseChangeQuotientStatement
import Definitions.hex_21.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SmulMemSpanOver
import Definitions.hex_0e.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_Imports
import Definitions.hex_5a.hex_78.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CharacterLatticeBaseChangeFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.LatticeGoodness GlobalTheory.CompanionTheory.Ar.Num.LatticeGoodness.KerBC
open GlobalTheory.CompanionTheory.Ar.Num
variable {o Ω C : Type} [CommRing o] [Field Ω] [Field C] [Algebra o Ω] [Algebra o C] [Algebra Ω C]
  [IsScalarTower o Ω C] (R : Subalgebra o Ω) (RC : Subalgebra o C)
  (hR : ∀ a ∈ R, algebraMap Ω C a ∈ RC)
  {A Ac : Type} [AddCommGroup A] [Module Ω A] [AddCommGroup Ac] [Module C Ac] [Module Ω Ac]
  [IsScalarTower Ω C Ac]
  {B Bc : Type} [AddCommGroup B] [Module Ω B] [AddCommGroup Bc] [Module C Bc] [Module Ω Bc]
  [IsScalarTower Ω C Bc]
  {S Sc : Type} [AddCommGroup S] [Module Ω S] [AddCommGroup Sc] [Module C Sc] [Module Ω Sc]
  [IsScalarTower Ω C Sc]
  (a : A →ₗ[Ω] Ac) (b : B →ₗ[Ω] Bc) (c : S →ₗ[Ω] Sc)
include hR

theorem GlobalTheory.CompanionTheory.Ar.Num.LatticeGoodness.KerBC.core (ha : IsBaseChange C a) (hb : IsBaseChange C b) (hc : IsBaseChange C c)
    (Gam : AddSubgroup (A × B)) (Del : AddSubgroup (B × S)) (hh : AddSubgroup B) (n₁ n₂ n₃ : ℕ)
    (hGs : ∀ x ∈ R, ∀ v ∈ Gam, x • v ∈ Gam) (hDs : ∀ x ∈ R, ∀ v ∈ Del, x • v ∈ Del)
    (hhs : ∀ x ∈ R, ∀ v ∈ hh, x • v ∈ hh)
    (f₁ : LocFree R n₁ (Del.map (AddMonoidHom.fst B S)))
    (hle : hh ≤ Del.map (AddMonoidHom.fst B S))
    (f₂ : LocFree R n₂ ((Del ⊓ hh.prod (⊤ : AddSubgroup S) : AddSubgroup (B × S)).map
      (AddMonoidHom.snd B S)))
    (f₃ : LocFree R n₂ (Del.map (AddMonoidHom.snd B S)))
    (f₄ : LocFree R n₃ (Gam.map (AddMonoidHom.snd A B)))
    (hGD : Gam.map (AddMonoidHom.snd A B) = Del.comap (AddMonoidHom.inl B S)) :
    (spanOver RC (Prod.map a b '' Gam) ⊓
        (⊤ : AddSubgroup Ac).prod (spanOver RC (b '' hh))).map (AddMonoidHom.fst Ac Bc) =
      spanOver RC (a '' (Gam ⊓ (⊤ : AddSubgroup A).prod hh : AddSubgroup (A × B)).map
        (AddMonoidHom.fst A B)) := by sorry
