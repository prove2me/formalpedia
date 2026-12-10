-- Prove2me | Theorems.hex_91.hex_5f.Thm_GlobalTheory_GenericDescent_exists_genericMap
-- name    : GlobalTheory.GenericDescent.exists_genericMap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T08:47:02.88265+00:00
-- url     : https://prove2.me/theorems/915f1407-eeed-5dee-9f91-c22e39372497
-- title:
--   Generic Descent: exists generic Map
-- statement:
--   The Generic Descent construction uses the exists generic Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsGenericFibreOpenEmbedding.lean#L165-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsGenericFibreOpenEmbedding.lean#L165-L195

import Mathlib
import Definitions.hex_de.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SysExOfPol
import Definitions.hex_f7.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OpenImmersionCompStructureEqGeneric
import Definitions.hex_2d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CoefficientFieldIntegersDedekindFractionField
import Definitions.hex_22.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModelFiniteOverModuliModelDescends
import Definitions.hex_b2.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsQProjOverBaseChangeAndFiniteRestrict
import Definitions.hex_af.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsGaloisCoverOfIsQProjOver
import Definitions.hex_b8.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GaloisCoverDescentAndCartesianSquares
import Definitions.hex_b4.hex_96.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_NotIsGaloisCoverTrivial
import Definitions.hex_c2.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGenericFibreOpenEmbedding
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.ZM
open GlobalTheory GlobalTheory.GenericDescent
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}

theorem GlobalTheory.GenericDescent.exists_genericMap (hM : PolMapSt) {Xo : Moduli D l} {c₁ c₂ : Coeff l}
    (Z₁ : Model Xo c₁ (algebraMap (𝓞 c₁.F) c₁.F)) (Z₂ : Model Xo c₂ (algebraMap (𝓞 c₂.F) c₂.F))
    (BD₁ : EffCartierData Z₁.X) (BD₂ : EffCartierData Z₂.X) {φ : InvFun (𝓞 E)} {m : ℕ} (htw : IsTwInv H φ)
    (h₁ : IsPol φ m Z₁ BD₁) (h₂ : IsPol φ m Z₂ BD₂) (f : c₂.F →+* c₁.F) (r : Xo.XF c₁ ⟶ Xo.XF c₂)
    (hr₁ : r ≫ pullback.fst _ _ = pullback.fst _ _) (hr₂ : r ≫ pullback.snd _ _ = pullback.snd _ _ ≫ spMap f) :
    ∃ (π : Z₁.X ⟶ Z₂.X) (hπ : π ≫ Z₂.s = Z₁.s ≫ spMap (RingOfIntegers.mapRingHom f))
      (e : pullback Z₁.s (spMap (algebraMap (𝓞 c₁.F) c₁.F)) ⟶ pullback Z₂.s (spMap (algebraMap (𝓞 c₂.F) c₂.F))),
      IsFinite (pullback.lift π Z₁.s hπ) ∧ e ≫ pullback.fst _ _ = pullback.fst _ _ ≫ π ∧
      e ≫ pullback.snd _ _ = pullback.snd _ _ ≫ spMap f ∧ Z₁.jQ ≫ e = r ≫ Z₂.jQ := by sorry
