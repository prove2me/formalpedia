-- Prove2me | Theorems.hex_ba.hex_b3.Thm_GlobalTheory_ZJ_GenericInv_pull_eq
-- name    : GlobalTheory.ZJ.GenericInv.pull_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T21:34:44.638804+00:00
-- url     : https://prove2.me/theorems/bab3cf1c-c3b0-497e-93a1-83c39c21fd84
-- title:
--   Generic Inv: pull eq
-- statement:
--   The Generic Inv construction uses the pull eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/GenericInvariantsGeneratedByRatios.lean#L231-L257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/GenericInvariantsGeneratedByRatios.lean#L231-L257

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_c5.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfTorusBased
import Definitions.hex_63.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsScalMulEqZero
import Definitions.hex_f9.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LinearMapEqZeroOfOneTmulMemRange
import Definitions.hex_f9.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PullPullAndSplitPull
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_a4.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenericInvariantsGeneratedByRatios
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
noncomputable section
open GlobalTheory GlobalTheory.ZJ GlobalTheory.ZJ.GenericInv
open SplitPull
open scoped TensorProduct

theorem GlobalTheory.ZJ.GenericInv.pull_eq {S S' : Scheme.{0}} {f : S' ⟶ S} {G : Over S} [GrpObj G] {G' : Over S'} [GrpObj G']
    {F : G'.left ⟶ G.left} [IsAffineHom F] (hF : IsGrpPullback G' G f F) (C : Charts G.left) {a}
    (V : G.left.Opens) (x : Γ(G.left, V))
    (H : ∀ (Y : Over S') (k g : Y ⟶ G'), (C.pull F).InK a k → ∀ h h',
      ((k * g).left.appLE (F ⁻¹ᵁ V) ⊤ h').hom ((F.app V).hom x) =
        (g.left.appLE (F ⁻¹ᵁ V) ⊤ h).hom ((F.app V).hom x))
    {E : Over S} {k₀ g₀ : E ⟶ G} (hk₀ : C.InK a k₀) (hg₀ : ⊤ ≤ g₀.left ⁻¹ᵁ V) (hm₀ : ⊤ ≤ (k₀ * g₀).left ⁻¹ᵁ V) :
    (pullback.fst E.hom f).appTop.hom (((k₀ * g₀).left.appLE V ⊤ hm₀).hom x) =
      (pullback.fst E.hom f).appTop.hom ((g₀.left.appLE V ⊤ hg₀).hom x) := by sorry
