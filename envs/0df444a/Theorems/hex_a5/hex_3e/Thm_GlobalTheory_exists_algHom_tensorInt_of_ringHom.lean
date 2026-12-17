-- Prove2me | Theorems.hex_a5.hex_3e.Thm_GlobalTheory_exists_algHom_tensorInt_of_ringHom
-- name    : GlobalTheory.exists_algHom_tensorInt_of_ringHom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:40:27.801393+00:00
-- url     : https://prove2.me/theorems/a53e57a5-0f1d-51e3-aaf3-d307a7cc44a9
-- title:
--   Global Theory: exists alg Hom tensor Int of ring Hom
-- statement:
--   The Global Theory construction uses the exists alg Hom tensor Int of ring Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalSectionOfCoefficientSpec.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalSectionOfCoefficientSpec.lean#L11-L15

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
import Definitions.hex_fd.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefSpecMap
import Definitions.hex_f2.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSectionOfCoefficientSpec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory

theorem GlobalTheory.exists_algHom_tensorInt_of_ringHom (R₀ : Type) {A S : Type} [CommRing R₀] [CommRing A] [CommRing S]
    [Algebra R₀ S] (ψ : A →+* S) :
    ∃ g : R₀ ⊗[ℤ] A →ₐ[R₀] S, ∀ a, g (1 ⊗ₜ[ℤ] a) = ψ a := by sorry
