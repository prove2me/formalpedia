-- Prove2me | Theorems.hex_86.hex_6b.Thm_GlobalTheory_TrueGeo_SmallSec_exists_point
-- name    : GlobalTheory.TrueGeo.SmallSec.exists_point
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T18:45:18.263606+00:00
-- url     : https://prove2.me/theorems/866be2b6-aa8f-5076-a288-e5c694d392f2
-- title:
--   Small Sec: exists point
-- statement:
--   The Small Sec construction uses the exists point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsRatSecOfPull.lean#L57-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsRatSecOfPull.lean#L57-L102

import Mathlib
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Definitions.hex_33.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosedPointGeometricFibresFinite
import Definitions.hex_f5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsValuationSubringLiftOfSpecialFibre
import Definitions.hex_c1.hex_b2.Def_ReciprocityTheory_GaloisValuations_GlobalB
import Definitions.hex_77.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsRatSecOfPull
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap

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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar
open scoped Pointwise
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.SmallSec
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.TrueGeo.SmallSec.exists_point (S : Type) [CommRing S] [IsDomain S] [Algebra (𝓞 F) S]
    [Algebra.FiniteType (𝓞 F) S] (hinj : Function.Injective (algebraMap (𝓞 F) S)) (m : Ideal S)
    [hm : m.IsMaximal] (hmO : m.comap (algebraMap (𝓞 F) S) ≠ ⊥) {t : S} (ht : t ≠ 0) :
    ∃ (v : HeightOneSpectrum (𝓞 F)) (e : Ext v) (φ : S →+* AlgebraicClosure F),
      (∀ a : 𝓞 F, φ (algebraMap _ _ a) = algebraMap F _ (a : F)) ∧ (∀ s, e.w (φ s) ≤ 1) ∧
      (∀ s ∈ m, e.w (φ s) < 1) ∧ φ t ≠ 0 := by sorry
