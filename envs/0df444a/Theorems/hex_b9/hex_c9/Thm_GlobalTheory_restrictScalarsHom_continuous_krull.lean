-- Prove2me | Theorems.hex_b9.hex_c9.Thm_GlobalTheory_restrictScalarsHom_continuous_krull
-- name    : GlobalTheory.restrictScalarsHom_continuous_krull
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:17:29.30772+00:00
-- url     : https://prove2.me/theorems/b9c98f68-6631-47ad-be41-664a6f6591ac
-- title:
--   Global Theory: restrict Scalars Hom continuous krull
-- statement:
--   The Global Theory construction uses the restrict Scalars Hom continuous krull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RestrictScalarsHomContinuousKrull.lean#L8-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RestrictScalarsHomContinuousKrull.lean#L8-L37

import Mathlib
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_42.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocUnitApply
import Definitions.hex_19.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RestrictScalarsHomContinuousKrull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host GlobalTheory.HeckeGal GlobalTheory.NormCompat
open GlobalTheory

theorem GlobalTheory.restrictScalarsHom_continuous_krull (E Ω : Type) [Field E] [Field Ω] [Algebra E Ω]
    (K : IntermediateField E Ω) :
    Continuous (AlgEquiv.restrictScalarsHom E : G K Ω →* G E Ω) := by sorry
