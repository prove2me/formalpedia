-- Prove2me | Theorems.hex_56.hex_5c.Thm_GlobalTheory_TrueGeo_BddFin_exists_bound
-- name    : GlobalTheory.TrueGeo.BddFin.exists_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T18:46:49.064511+00:00
-- url     : https://prove2.me/theorems/565c1540-49ea-54b9-8581-022829e201f2
-- title:
--   Bdd Fin: exists bound
-- statement:
--   The Bdd Fin construction uses the exists bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsBoundAffine.lean#L68-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsBoundAffine.lean#L68-L91

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_77.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsRatSecOfPull
import Definitions.hex_fd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuativeExtensionPoint
import Definitions.hex_e4.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBoundAffine
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972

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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.BddFin
open SmallSec
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.TrueGeo.BddFin.exists_bound {X : Scheme.{0}} [IsIntegral X] [CompactSpace X] (p : X ⟶ Sp (𝓞 F)) {ι : Type}
    (U : ι → X.Opens) (hU : ∀ x, ∃ i, x ∈ U i) (h : ι → X.functionField)
    (hgen : ∀ i, ∀ z ∈ U i, (p z).asIdeal = ⊥ → RegAt z (h i)) :
    ∃ a : 𝓞 F, a ≠ 0 ∧ ∀ (v : HeightOneSpectrum (𝓞 F)) (e : Ext v) (yt : Sp e.O ⟶ X),
      (spMap e.O.subtype ≫ yt) ≫ p =
        spMap (algebraMap F (AlgebraicClosure F)) ≫ spMap (algebraMap (𝓞 F) F) →
      ∃ i, ⊤ ≤ yt ⁻¹ᵁ U i ∧ (RegAt (below (spMap e.O.subtype ≫ yt)) (h i) →
      NumberField.HeightOneSpectrum.adicAbv F v a * e.w (valAt (spMap e.O.subtype ≫ yt) (h i)) ≤ 1) := by sorry
