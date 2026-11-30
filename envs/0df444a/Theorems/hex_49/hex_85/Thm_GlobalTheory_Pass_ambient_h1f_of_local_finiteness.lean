-- Prove2me | Theorems.hex_49.hex_85.Thm_GlobalTheory_Pass_ambient_h1f_of_local_finiteness
-- name    : GlobalTheory.Pass.ambient_h1f_of_local_finiteness
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:16:14.812338+00:00
-- url     : https://prove2.me/theorems/4985d076-7800-5203-9a8f-1c493b2e43bd
-- title:
--   Pass: ambient h1f of local finiteness
-- statement:
--   The Pass construction uses the ambient h1f of local finiteness property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AmbientH1fOfLocalFiniteness.lean#L13-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AmbientH1fOfLocalFiniteness.lean#L13-L24

import Mathlib
import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_70.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodORingOfIntegers
import Definitions.hex_17.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PeriodDataCrystallineAdmissibleStatement
import Definitions.hex_24.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalH1fFiniteDimensionalStatement
import Definitions.hex_7f.hex_79.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualContinuousIntegralOverEnlargedCoeffStatement
import Definitions.hex_3c.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AmbientH1fOfLocalFiniteness
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory GlobalTheory.Pass

theorem GlobalTheory.Pass.ambient_h1f_of_local_finiteness : Formalism.GaloisCohomology.LocalFinitenessK → ∀ (D : D7) (i : D.nd.Loc)
    (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i) (dc : TruncatedSeriesCountingIdentities.Decl D i),
    Continuous (fun g => ((ρ π g : GL (Fin D.R.r) (D.nd.O i)) : Matrix (Fin D.R.r) (Fin D.R.r) (D.nd.O i))) →
    EmbeddingTypes.H1fFiniteRankTorsion (D := D) i ρ π dc := by sorry
