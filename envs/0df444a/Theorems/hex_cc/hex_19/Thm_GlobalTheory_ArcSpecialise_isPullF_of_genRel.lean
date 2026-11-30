-- Prove2me | Theorems.hex_cc.hex_19.Thm_GlobalTheory_ArcSpecialise_isPullF_of_genRel
-- name    : GlobalTheory.ArcSpecialise.isPullF_of_genRel
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:48:07.129048+00:00
-- url     : https://prove2.me/theorems/cc19a761-427e-45b7-a2d0-5bba45a48e32
-- title:
--   Arc Specialise: is Pull F of gen Rel
-- statement:
--   The Arc Specialise construction uses the is Pull F of gen Rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/IsPullFOfGenRel.lean#L251-L293
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/IsPullFOfGenRel.lean#L251-L293

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_e0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCommonField
import Definitions.hex_3f.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TraceFormTwistIsoOfPullback
import Definitions.hex_d6.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPullFOfGenRel
import Theorems.hex_03.hex_0c.Thm_GlobalTheory_ArcPull_exists_down_om
import Theorems.hex_be.hex_e1.Thm_GlobalTheory_ArcPull_mul_push
import Theorems.hex_dd.hex_ae.Thm_GlobalTheory_ArcPull_pmaps_om
import Theorems.hex_8d.hex_cc.Thm_GlobalTheory_ArcTransport_cub_push
import Theorems.hex_28.hex_d8.Thm_GlobalTheory_ArcTransport_genRel_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcSpecialise
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ArcPull (om pmaps_om exists_down_om mul_push)
open GlobalTheory.ArcTransport (unitStk genRel_val cub_push GtRel)
open scoped CategoryTheory.Obj
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {f : R →+* R'} {D : DegPre R}
  {D' : DegPre R'} {Φ : D'.P.A.left ⟶ D.P.A.left}
variable {F : Type} [Field F] [Algebra (FractionRing R) F]

theorem GlobalTheory.ArcSpecialise.isPullF_of_genRel (gp : IsGrpPullback D'.P.A D.P.A (spMap f) Φ) {w : LB.Iso D'.P.L (D.P.L.pull Φ)}
    (hw : w.IsGen) {e : D.X ≃+ D'.X} {g₀ : GtPtF D F} {T : Over (Sp R')} {h : T.left ⟶ Sp F}
    {u : D.X → Γ(T.left, ⊤)ˣ} {g : GtPt D' T} (hb : g.b.left ≫ Φ = h ≫ g₀.b.left)
    (hv : ∀ χ χ', e χ = χ' →
      ∀ (Z : Scheme.{0}) (r : Z ⟶ T.left) (z : Z) J J', Good D.P.L z J → Good D'.P.L z J' →
        gm r z ⊤ (u χ) * val (g₀.s χ) (r ≫ h) z J =
          (∏ i, om w z J J' (r ≫ DegPre.gtφT D' T g.b χ' i) ^ DegPre.gtε i) * val (g.s χ') r z J')
    {F₁ : Type} [Field F₁] [Algebra (FractionRing R) F₁] [Algebra (FractionRing R') F₁] (r : Sp F₁ ⟶ T.left)
    (hr : r ≫ T.hom = (TF (R := R') F₁).hom)
    {g₁ : GtPtF D F₁} (hb₁ : g₁.b.left = (r ≫ h) ≫ g₀.b.left)
    (hs₁ : ∀ χ, LB.Gen.Corr D.P.L _ _ _ _ (g₁.s χ) (LB.pullGen D.P.L _ _ (g₀.s χ) (r ≫ h)))
    {v : D.X → F₁ˣ} (huv : ∀ χ (y : Sp F₁), gm r y ⊤ (u χ) = unitStk y (v χ))
    {g' : GtPtF D' F₁} (H : GtRel w e v g₁ g') : GtPt.IsPullF F₁ r g g' := by sorry
