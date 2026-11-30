-- Prove2me | Theorems.hex_d2.hex_a4.Thm_GlobalTheory_TorsTuple_exists_point
-- name    : GlobalTheory.TorsTuple.exists_point
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:43:26.442928+00:00
-- url     : https://prove2.me/theorems/d2a4ad8d-6e5c-42b0-b045-ad5eec048e64
-- title:
--   Tors Tuple: exists point
-- statement:
--   The Tors Tuple construction uses the exists point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsFlatUniversalTorsionTuple.lean#L66-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsFlatUniversalTorsionTuple.lean#L66-L97

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_ba.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThGerm
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_22.hex_29.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsLocallyNoetherian
import Definitions.hex_a2.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFlatUniversalTorsionTuple
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.TorsTuple

theorem GlobalTheory.TorsTuple.exists_point {X : Scheme.{0}} (R : Over X) [IsAffineHom R.hom] [Flat R.hom] (S : Type) [CommRing S]
    (x0 : Sp S ⟶ X) :
    ∃ (B : Type) (_ : CommRing B) (φ : S →+* B) (w : Over.mk (spMap φ ≫ x0) ⟶ R), φ.Flat ∧
      ∀ (T : Type) [CommRing T] (ψ : S →+* T) (u : Over.mk (spMap ψ ≫ x0) ⟶ R),
        ∃ χ : B →+* T, χ.comp φ = ψ ∧ u.left = spMap χ ≫ w.left := by sorry
