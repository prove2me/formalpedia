-- Prove2me | Theorems.hex_98.hex_f8.Thm_GlobalTheory_DepthZeroBridge_redThrough_eq_of_val_sub_lt_one
-- name    : GlobalTheory.DepthZeroBridge.redThrough_eq_of_val_sub_lt_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:50:55.743735+00:00
-- url     : https://prove2.me/theorems/98f8def6-b88b-52a9-86ad-9977d0b8bc55
-- title:
--   Depth Zero Bridge: red Through eq of val sub lt one
-- statement:
--   The Depth Zero Bridge construction uses the red Through eq of val sub lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DepthZeroInertiaOfLanglands.lean#L20-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DepthZeroInertiaOfLanglands.lean#L20-L32

import Mathlib
import Definitions.hex_cf.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroTypeInertia_4c9c4d72e43f0fb4
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_10.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIneOfUnit
import Definitions.hex_e0.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExtensionUnramifiedAtOnePlaceStatement
import Definitions.hex_c3.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KummerCharacterFactorsAbsoluteGaloisAbelianizatiStatement
import Definitions.hex_61.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalArtinInertiaIsUnitAtStatement
import Definitions.hex_1f.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegerApproxUnitAdicCompletionStatement
import Definitions.hex_b1.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsResidueFieldEmbeddingPlaceOverStatement
import Definitions.hex_e7.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRegularCharacterLabelRootProductStatement
import Definitions.hex_e1.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DepthZeroInertiaOfLanglands
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host GlobalTheory.HeckeGal GlobalTheory.WeilDeligne GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.GLq GlobalTheory.SmGL Formalism.L2.NT
open GlobalTheory GlobalTheory.DepthZeroBridge
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

theorem GlobalTheory.DepthZeroBridge.redThrough_eq_of_val_sub_lt_one {Ω : Type} [Field Ω] (A : ValuationSubring Ω) {l : ℕ} [Fact l.Prime]
    (κ : IsLocalRing.ResidueField A ≃+* Formalism.CyclotomicNorms.Fbar l) {a b : Ω} (ha : a ∈ A) (hab : A.valuation (a - b) < 1) :
    redThrough A κ a = redThrough A κ b := by sorry
