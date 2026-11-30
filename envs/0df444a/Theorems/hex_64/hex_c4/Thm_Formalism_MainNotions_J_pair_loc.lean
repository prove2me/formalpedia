-- Prove2me | Theorems.hex_64.hex_c4.Thm_Formalism_MainNotions_J_pair_loc
-- name    : Formalism.MainNotions.J.pair_loc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:45:50.903086+00:00
-- url     : https://prove2.me/theorems/64c49d09-0174-5e79-940e-302a0b978931
-- title:
--   J: pair loc
-- statement:
--   The J construction uses the pair loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLj.lean#L42-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLj.lean#L42-L65

import Definitions.hex_97.hex_a2.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLi
import Definitions.hex_62.hex_b2.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.WeilJacquetShalikaLaw
variable {D : D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.J.pair_loc (D : D7) (w : D.what₂.places.Pl) (k : ℤ) {V : Type} [AddCommGroup V] [Module D.what₂.LL V]
    [Module (NumberField.RingOfIntegers D.what₂.LL) V] (Λ : Submodule (NumberField.RingOfIntegers D.what₂.LL) V) (l : V → ℂ)
    (h0 : l 0 = 0) (hadd : ∀ x y, l (x + y) = l x + l y) (hsm : ∀ (a : D.what₂.LL) x, l (a • x) = D.what₂.embLL a * l x)
    (h : ∀ x ∈ Λ, ∃ y : D.what₂.LL, D.what₂.embLL y = l x ∧ ((k : ℤ) : WithTop ℤ) ≤ D.what₂.places.val w y) :
    ∀ z ∈ locW D.what₂.places w Λ, ∃ y : D.what₂.LL, D.what₂.embLL y = l z ∧ ((k : ℤ) : WithTop ℤ) ≤ D.what₂.places.val w y := by sorry
