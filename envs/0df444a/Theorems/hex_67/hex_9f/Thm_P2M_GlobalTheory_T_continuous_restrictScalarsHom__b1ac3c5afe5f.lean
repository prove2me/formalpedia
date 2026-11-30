-- Prove2me | Theorems.hex_67.hex_9f.Thm_P2M_GlobalTheory_T_continuous_restrictScalarsHom__b1ac3c5afe5f
-- name    : P2M_GlobalTheory_T_continuous_restrictScalarsHom__b1ac3c5afe5f
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T22:51:00.417308+00:00
-- url     : https://prove2.me/theorems/679f6e68-8b74-40bd-a466-d0864e598391
-- title:
--   P2 M Global Theory T continuous restrict Scalars Hom  b1ac3c5afe5f: P2 M Global Theory T continuous restrict Scalars Hom  b1ac3c5afe5f
-- statement:
--   The P2 M Global Theory T continuous restrict Scalars Hom  b1ac3c5afe5f construction uses the P2 M Global Theory T continuous restrict Scalars Hom  b1ac3c5afe5f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RestrictScalarsHomContinuousKrullStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RestrictScalarsHomContinuousKrullStatement.lean#L8-L9

import Mathlib
import Definitions.hex_19.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RestrictScalarsHomContinuousKrull
import Mathlib
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_42.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocUnitApply
import Definitions.hex_30.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RestrictScalarsHomContinuousKrullStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host GlobalTheory.HeckeGal GlobalTheory.NormCompat
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_continuous_restrictScalarsHom__b1ac3c5afe5f : ∀ (E Ω : Type) [Field E] [Field Ω] [Algebra E Ω] (K : IntermediateField E Ω), Continuous (AlgEquiv.restrictScalarsHom E : G K Ω →* G E Ω) := by sorry

alias «GlobalTheory».«T».«continuous_restrictScalarsHom'» := P2M_GlobalTheory_T_continuous_restrictScalarsHom__b1ac3c5afe5f
