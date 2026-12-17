-- Prove2me | Theorems.hex_b3.hex_74.Thm_GlobalTheory_ShFam_GalCarry_AnyFrame_compare
-- name    : GlobalTheory.ShFam.GalCarry.AnyFrame.compare
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:53:51.606095+00:00
-- url     : https://prove2.me/theorems/b3745d35-61f8-586c-ac22-ff4589992031
-- title:
--   Any Frame: compare
-- statement:
--   The Any Frame construction uses the compare property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TriEquationLogIndependent.lean#L68-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TriEquationLogIndependent.lean#L68-L96

import Mathlib
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
import Definitions.hex_45.hex_40.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GrNormPosOfBasis
import Definitions.hex_d5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ScaleZeroComp
import Definitions.hex_f2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IoOfLeOneIff
import Definitions.hex_ad.hex_85.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LinearIndependentOfCutSec
import Definitions.hex_80.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriEquationLogIndependent
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_3e.hex_89.Thm_GlobalTheory_FirstSlot_compare
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_cb.hex_40.Thm_GlobalTheory_LevelTheta_Above_compare
import Theorems.hex_c6.hex_8a.Thm_GlobalTheory_SecondPosition_compare
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_af.hex_2e.Thm_GlobalTheory_TransferCompare_compare
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk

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
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar
open GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.GalCarry GlobalTheory.TrueGeo
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.GalCarry GlobalTheory.ShFam.GalCarry.AnyFrame
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
variable {O : Type} [CommRing O] {β : O →+* c.F} {Z : Model Xo c β} {F : Type} [Field F] {e : F ≃+* c.F}
  (Y : FlagCpt Z e)

theorem GlobalTheory.ShFam.GalCarry.AnyFrame.compare {y₀ : Y.Y.X} {χ χ₁ : c.F →+* Y.Y.X.presheaf.stalk y₀}
    {f : EigFrame Z χ (stalkPt Y.Y y₀ ≫ Y.π ≫ genι Z)} {f₁ : EigFrame Z χ₁ (stalkPt Y.Y y₀ ≫ Y.π ≫ genι Z)}
    {t t₁ : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → Y.Y.Fnˣ}
    (a : f.Tri (algebraMap (Y.Y.X.presheaf.stalk y₀) Y.Y.X.functionField) Y.f0 t)
    (a₁ : f₁.Tri (algebraMap (Y.Y.X.presheaf.stalk y₀) Y.Y.X.functionField) Y.f0 t₁) :
    ∃ u : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → (Y.Y.X.presheaf.stalk y₀)ˣ,
      (∀ τ i, t₁ τ i = t τ i * Units.map (algebraMap _ Y.Y.X.functionField).toMonoidHom (u τ i)) ∧
      ∀ τ i, ∃ cf : Fin (Dw.mult τ) → Y.Y.X.presheaf.stalk y₀, cf i = u τ i ∧ (∀ k, i < k → cf k = 0) ∧
        IsCombAtG Z.t (stalkPt Y.Y y₀ ≫ Y.π ≫ genι Z) (f₁.v τ) cf (f.v τ i) := by sorry
