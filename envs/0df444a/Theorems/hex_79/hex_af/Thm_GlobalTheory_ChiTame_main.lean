-- Prove2me | Theorems.hex_79.hex_af.Thm_GlobalTheory_ChiTame_main
-- name    : GlobalTheory.ChiTame.main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:43:44.925693+00:00
-- url     : https://prove2.me/theorems/79aff834-e33b-51e0-b7a9-25da7bd95d4a
-- title:
--   Chi Tame: main
-- statement:
--   The Chi Tame construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FirstCharacterTrivialWildInertiaTypePrime.lean#L10-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FirstCharacterTrivialWildInertiaTypePrime.lean#L10-L38

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_fb.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalGlobalCompatibilityAtTypes
import Definitions.hex_c2.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FirstCharacterTrivialWildInertiaTypePrime
import Theorems.hex_36.hex_1c.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_main
import Theorems.hex_8a.hex_d7.Thm_GlobalTheory_RootsOfUnityInjectiveInertiaEigenvalues_main
import Theorems.hex_93.hex_a2.Thm_GlobalTheory_WildAdditive_main
import Theorems.hex_7e.hex_d8.Thm_GlobalTheory_WildSetSQ_main
import Theorems.hex_92.hex_71.Thm_GlobalTheory_WildUnipotent_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory GlobalTheory.ChiTame

theorem GlobalTheory.ChiTame.main : ∀ (D : D7) (i : D.nd.Loc) (k : Fin 2) (v : D.nd.PlG k), D.nd.l i ≠ D.host.g k → ∀ s ∈ wildSet D.nd (D.nd.plOm.1 (D.naut.plGw k v)), D.nd.chi i 1 s = 1 := by sorry
