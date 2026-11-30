-- Prove2me | Theorems.hex_c1.hex_55.Thm_GlobalTheory_CompanionTheory_CharOfLowK_roots_prod_X_sub_C
-- name    : GlobalTheory.CompanionTheory.CharOfLowK.roots_prod_X_sub_C
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T16:31:53.17993+00:00
-- url     : https://prove2.me/theorems/c155fca9-e3ae-5019-9268-575c4ec44487
-- title:
--   Char Of Low K: roots prod X sub C
-- statement:
--   The Char Of Low K construction uses the roots prod X sub C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ExistsPermOfCapPEq.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ExistsPermOfCapPEq.lean#L12-L18

import Mathlib
import Definitions.hex_9a.hex_b6.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_SimpleDistinctness_ScalarCharacterOfL2Embedding
import Definitions.hex_04.hex_af.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_DiscreteSeriesCharacters_DiscreteSeriesInfinitesimalCharacter
import Definitions.hex_98.hex_7f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_WeylGroupActions_ExistsIsAlgebraicRatFuncFractionRingDedekind
import Definitions.hex_58.hex_2d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ExistsPermOfCapPEq
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CharOfLowK

theorem GlobalTheory.CompanionTheory.CharOfLowK.roots_prod_X_sub_C {n : ℕ} (k : Fin n → ℂ) :
    (∏ a, (Polynomial.X - Polynomial.C (k a))).roots = Multiset.map k Finset.univ.val := by sorry
