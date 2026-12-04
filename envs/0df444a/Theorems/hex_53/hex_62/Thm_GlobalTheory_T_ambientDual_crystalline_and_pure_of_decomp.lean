-- Prove2me | Theorems.hex_53.hex_62.Thm_GlobalTheory_T_ambientDual_crystalline_and_pure_of_decomp
-- name    : GlobalTheory.T.ambientDual_crystalline_and_pure_of_decomp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:57:44.963975+00:00
-- url     : https://prove2.me/theorems/5362d877-245d-5991-8f51-a7cb826f3aed
-- title:
--   T: ambient Dual crystalline and pure of decomp
-- statement:
--   The T construction uses the ambient Dual crystalline and pure of decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AmbientDualCrystallineAndPureOfDecompStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AmbientDualCrystallineAndPureOfDecompStatement.lean#L6-L7

import Mathlib
import Definitions.hex_b5.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AmbientDualCrystallineAndPureOfDecomp
import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_e8.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AmbientDualCrystallineAndPureOfDecompStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.ambientDual_crystalline_and_pure_of_decomp : ∀ (D : D7) (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))) (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i) (dc : TruncatedSeriesCountingIdentities.Decl D i), TruncatedSeriesCountingIdentities.admG2 (D := D) i r ρ π → TruncatedSeriesCountingIdentities.SemisimpleDecomposition (D := D) i r ρ π → EmbeddingTypes.ambW (D := D) i ρ π dc ∧ EmbeddingTypes.ambT2 (D := D) i ρ π dc := by sorry
