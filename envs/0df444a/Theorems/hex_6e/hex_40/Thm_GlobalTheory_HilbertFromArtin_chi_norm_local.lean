-- Prove2me | Theorems.hex_6e.hex_40.Thm_GlobalTheory_HilbertFromArtin_chi_norm_local
-- name    : GlobalTheory.HilbertFromArtin.chi_norm_local
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T08:51:18.715507+00:00
-- url     : https://prove2.me/theorems/6e405d18-7fa3-5ae7-9027-d57ede021ec5
-- title:
--   Hilbert From Artin: chi norm local
-- statement:
--   The Hilbert From Artin construction uses the chi norm local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HilbertClassFieldOfGlobalArtinReciprocity.lean#L34-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HilbertClassFieldOfGlobalArtinReciprocity.lean#L34-L74

import Mathlib
import Definitions.hex_5b.hex_f8.Def_ReciprocityTheory_NeutralLocalFields_HilbertClassField
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_21.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemConnectedComponentOfOneOfPos
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
import Definitions.hex_14.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbsoluteGaloisAbelianizationEqOneOfMemOpenSubgro
import Definitions.hex_5c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenIdeleSubgroupContainsCongruenceUnits
import Definitions.hex_76.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrobeniusRestrictScalarsPowModInertia
import Definitions.hex_6a.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntValuationNormEqSumResidueDegreeMul
import Definitions.hex_8f.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormCloseToOneOfCloseAbovePlace
import Definitions.hex_15.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinsetPlacesOverFinsetPlaces
import Definitions.hex_f2.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIdeleClassGroupHomOpenKernel
import Definitions.hex_41.hex_43.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertiaElementEqOneOrLiesAboveFinitePlace
import Definitions.hex_ef.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsNormNearNegOneAtRealPlaceStatement
import Definitions.hex_fa.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InfIdeleNegOneNotMemClosurePrincipalIdentityCompStatement
import Definitions.hex_34.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HilbertClassFieldOfGlobalArtinReciprocity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host GlobalTheory.HeckeGal
open GlobalTheory.NormCompat Neutral.HilbertClassField
open GlobalTheory GlobalTheory.HilbertFromArtin
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {art : Ideles E →* Gab E Ω}

theorem GlobalTheory.HilbertFromArtin.chi_norm_local (ha : IsGlobalArtin art) {B : Type} [CommGroup B] (χ : Gab E Ω →* B)
    (K : IntermediateField E Ω) [FiniteDimensional E K] [NumberField K]
    (hK : ∀ σ : G K Ω, χ (GlobalTheory.HeckeGal.toAb E Ω (σ.restrictScalars E)) = 1) (v : HeightOneSpectrum (𝓞 E))
    (hv : ∀ x, IsUnitAt v x → χ (art (localIdele E v x)) = 1) (a : Kˣ) :
    χ (art (locUnit E v (Units.map (Algebra.norm E (S := K)) a))) = 1 := by sorry
