-- Prove2me | Theorems.hex_7d.hex_68.Thm_Formalism_L2_G_Model_sandwich
-- name    : Formalism.L2.G.Model.sandwich
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:35:08.645955+00:00
-- url     : https://prove2.me/theorems/7d681651-c1fd-5607-b258-7d6e0f37319f
-- title:
--   Model: sandwich
-- statement:
--   The Model construction uses the sandwich property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/Sandwich.lean#L187-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/Sandwich.lean#L187-L205

import Definitions.hex_51.hex_0f.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_SpanTopOf
import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Definitions.hex_13.hex_f0.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_ExistsHypothesesNonempty
import Definitions.hex_5f.hex_7b.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_Sandwich
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems
variable {p n' : ℕ} {W Qq O Kf : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
  [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O}

theorem Formalism.L2.G.Model.sandwich (D : Formalism.BasicNotions.D7) (h : HidaSetting p n' W Qq O Kf ι σ j w) (m : ℕ) (lam : Fin (m + 1) → ℤ)
    (hlam : Antitone lam) :
    (∀ x ∈ Submodule.map (MvPolynomial.mapAlgHom (Algebra.ofId O Kf)).toLinearMap
        (dualWeyl O (m + 1) (m + 1) (nuOf lam)),
      ((p : O) ^ Formalism.MainNotions.G.Joints.wExp p m lam) • x ∈
        Submodule.map (MvPolynomial.mapAlgHom (Algebra.ofId O Kf)).toLinearMap
          (weyl O (m + 1) (m + 1) le_rfl (nuOf lam))) ∧
    Submodule.map (MvPolynomial.mapAlgHom (Algebra.ofId O Kf)).toLinearMap
        (weyl O (m + 1) (m + 1) le_rfl (nuOf lam)) ≤
      Submodule.map (MvPolynomial.mapAlgHom (Algebra.ofId O Kf)).toLinearMap
        (dualWeyl O (m + 1) (m + 1) (nuOf lam)) := by sorry
