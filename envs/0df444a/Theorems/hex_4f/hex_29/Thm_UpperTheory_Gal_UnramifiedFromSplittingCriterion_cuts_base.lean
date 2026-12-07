-- Prove2me | Theorems.hex_4f.hex_29.Thm_UpperTheory_Gal_UnramifiedFromSplittingCriterion_cuts_base
-- name    : UpperTheory.Gal.UnramifiedFromSplittingCriterion.cuts_base
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:00:30.777106+00:00
-- url     : https://prove2.me/theorems/4f292055-3bb9-50f6-803e-4d050e5e8c6d
-- title:
--   Unramified From Splitting Criterion: cuts base
-- statement:
--   The Unramified From Splitting Criterion construction uses the cuts base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/InertiaQuadraticRamification/QuadraticCharTwistOfExistsOfInfinity.lean#L29-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/InertiaQuadraticRamification/QuadraticCharTwistOfExistsOfInfinity.lean#L29-L29

import Mathlib
import Definitions.hex_b7.hex_96.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_InertiaGenAlt
import Definitions.hex_0d.hex_e2.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_InertSplitAlt
import Definitions.hex_8b.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinitePlacesInertiaNotLeOpenSubgroupStatement
import Definitions.hex_05.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CuspidalTwistRamifiedCharNeSelf
import Definitions.hex_09.hex_af.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_QuadraticNormHeckeCharRamifiedBelowRamifiedPrime
import Definitions.hex_12.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_ExistsCompletionEquivOfHe
import Definitions.hex_93.hex_c2.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_QuadraticCharTwistOfExistsOfInfinity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.HeckeGal GlobalTheory.CuspRep UpperTheory.V.Published GlobalTheory.RealGal
open UpperTheory UpperTheory.Gal UpperTheory.Gal.UnramifiedFromSplittingCriterion
variable {E Ω : Type} [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]

theorem UpperTheory.Gal.UnramifiedFromSplittingCriterion.cuts_base : Cuts (Fld.base E Ω) ⊤ := by sorry
