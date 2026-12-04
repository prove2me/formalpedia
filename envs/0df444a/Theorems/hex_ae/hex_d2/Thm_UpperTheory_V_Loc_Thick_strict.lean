-- Prove2me | Theorems.hex_ae.hex_d2.Thm_UpperTheory_V_Loc_Thick_strict
-- name    : UpperTheory.V.Loc.Thick.strict
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T05:42:05.998888+00:00
-- url     : https://prove2.me/theorems/aed2cc7c-14c6-52e3-b8b9-92b2203da3c3
-- title:
--   Thick: strict
-- statement:
--   The Thick construction uses the strict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TypeDeformPer.lean#L183-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TypeDeformPer.lean#L183-L209

import Definitions.hex_29.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LocalPublishedTheorems
import Definitions.hex_7e.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TypeDeformAlg
import Definitions.hex_49.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsCrIff
import Definitions.hex_6b.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoRightExact
import Definitions.hex_35.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictCrystallineDeRhamFiniteExt
import Definitions.hex_fe.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TypeDeformPer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct Module UpperTheory.V.Loc
open UpperTheory UpperTheory.V UpperTheory.V.Loc UpperTheory.V.Loc.Thick
variable {l : ℕ} [Fact l.Prime]
variable {LL : Type} [Field LL] [Algebra ℚ_[l] LL] [FiniteDimensional ℚ_[l] LL]
  {V V' : Type} [AddCommGroup V] [Module LL V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] LL V] [FiniteDimensional LL V]
  [AddCommGroup V'] [Module LL V'] [Module ℚ_[l] V'] [IsScalarTower ℚ_[l] LL V'] [FiniteDimensional LL V']
open GlobalTheory.BKRightExact

theorem UpperTheory.V.Loc.Thick.strict (K : FinExt l) (ρ : Representation LL ↥(GK K) V)
    (ρ' : Representation LL ↥(GK K) V') (f : V →ₗ[LL] V') (hf : ∀ g x, f (ρ g x) = ρ' g (f x))
    (hs : Function.Surjective f) (h : IsDR ((PP l).PD K) ρ) (a : ℤ) :
      ∀ y ∈ DdR ((PP l).PD K) ρ' ⊓ FilV ((PP l).PD K) (LL := LL) (V := V') a,
        ∃ x ∈ DdR ((PP l).PD K) ρ ⊓ FilV ((PP l).PD K) (LL := LL) (V := V) a,
          AlgebraTensorModule.map f (LinearMap.id : Bdr l →ₗ[ℚ_[l]] Bdr l) x = y := by sorry
