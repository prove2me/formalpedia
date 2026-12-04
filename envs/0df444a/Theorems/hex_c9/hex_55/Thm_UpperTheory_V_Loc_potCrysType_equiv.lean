-- Prove2me | Theorems.hex_c9.hex_55.Thm_UpperTheory_V_Loc_potCrysType_equiv
-- name    : UpperTheory.V.Loc.potCrysType_equiv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T07:36:28.122485+00:00
-- url     : https://prove2.me/theorems/c955d963-56dc-53ec-b442-7ee303510628
-- title:
--   Loc: pot Crys Type equiv
-- statement:
--   The Loc construction uses the pot Crys Type equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TypeConj.lean#L88-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TypeConj.lean#L88-L109

import Definitions.hex_28.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsInertiaInfiniteCyclotomic
import Definitions.hex_28.hex_ae.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TypeConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal TensorProduct Module UpperTheory.V.Loc UpperTheory.V.U3
variable {l : ℕ} [Fact l.Prime] {A V V' : Type} [CommRing A] [Algebra ℚ_[l] A] [AddCommGroup V] [Module A V]
  [Module ℚ_[l] V] [IsScalarTower ℚ_[l] A V] [AddCommGroup V'] [Module A V'] [Module ℚ_[l] V']
  [IsScalarTower ℚ_[l] A V'] (e : V ≃ₗ[A] V')

theorem UpperTheory.V.Loc.potCrysType_equiv (K : FinExt l) {ρ : Representation A ↥(GK K) V}
    {ρ' : Representation A ↥(GK K) V'} (h : ∀ g x, e (ρ g x) = ρ' g (e x)) {n : ℕ} {m : ℤ → ℕ} {t : ↥(GK K) → A}
    (H : PotCrysType K ρ n m t) : PotCrysType K ρ' n m t := by sorry
