-- Prove2me | Theorems.hex_89.hex_fe.Thm_GlobalTheory_WeilDense_lifts_eq_of_lifts
-- name    : GlobalTheory.WeilDense.lifts_eq_of_lifts
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:08:04.072307+00:00
-- url     : https://prove2.me/theorems/89fed2b3-6b69-55a1-9ba1-319db4d7e3b1
-- title:
--   Weil Dense: lifts eq of lifts
-- statement:
--   The Weil Dense construction uses the lifts eq of lifts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WeilGroupDenseInDecomposition.lean#L15-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WeilGroupDenseInDecomposition.lean#L15-L31

import Mathlib
import Definitions.hex_8e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharZeroAdicCompletion
import Definitions.hex_31.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DecompositionGroupLocalGaloisIso
import Definitions.hex_58.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalEmbeddingWeilActionFiniteExtension
import Definitions.hex_11.hex_38.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasExponentZeroIff_7c7b69a025385da3
import Definitions.hex_d2.hex_25.Def_GroundTheory_LocalFields_ConductorReciprocity
import Definitions.hex_12.hex_69.Def_GroundTheory_LocalFields_LubinTateReciprocity
import Definitions.hex_f9.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilGroupDenseInDecomposition
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocDict GroundTheory.LocalField GroundTheory.LocalField.FormalGroup
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.WeilDense

theorem GlobalTheory.WeilDense.lifts_eq_of_lifts {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
    {w : HeightOneSpectrum (𝓞 E)} (ι : Ω →ₐ[E] Kbar w) (a b : GalLoc w) (σ : G E Ω)
    (ha : Lifts ι a σ) (hb : Lifts ι b σ) : a = b := by sorry
