-- Prove2me | Theorems.hex_70.hex_53.Thm_GlobalTheory_RescaleValues_vF_psi_rescale
-- name    : GlobalTheory.RescaleValues.vF_psi_rescale
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:34:11.869027+00:00
-- url     : https://prove2.me/theorems/7053ba30-a8ed-5b3c-8999-b7629d8d98c3
-- title:
--   Rescale Values: v F psi rescale
-- statement:
--   The Rescale Values construction uses the v F psi rescale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsDegenerationValuesOfRescaledTwisted.lean#L14-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsDegenerationValuesOfRescaledTwisted.lean#L14-L30

import Mathlib
import Definitions.hex_cd.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsStrict
import Definitions.hex_b4.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNumOf
import Definitions.hex_34.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDegenerationValuesOfRescaledTwisted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
open GlobalTheory.ModelData
open GlobalTheory GlobalTheory.RescaleValues

theorem GlobalTheory.RescaleValues.vF_psi_rescale {R : Type} [CommRing R] [IsDomain R] (D : DegPre R) {F : Type} [Field F]
    [Algebra (FractionRing R) F] (q : D.X → (FractionRing R)ˣ) (χ : D.X) {J : (Sp F ⟶ D.P.A.left) → D.P.L.ι}
    (hJ : ∀ ψ : Sp F ⟶ D.P.A.left, ⊤ ≤ ψ ⁻¹ᵁ D.P.L.U (J ψ)) :
    vF ((TauTwist.rescale D q).psi χ) (jFK (R := R) F) J =
      algebraMap (FractionRing R) F (q χ) * vF (D.psi χ) (jFK (R := R) F) J := by sorry
