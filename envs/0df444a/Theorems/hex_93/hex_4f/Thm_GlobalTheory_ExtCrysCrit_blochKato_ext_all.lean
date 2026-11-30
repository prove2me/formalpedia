-- Prove2me | Theorems.hex_93.hex_4f.Thm_GlobalTheory_ExtCrysCrit_blochKato_ext_all
-- name    : GlobalTheory.ExtCrysCrit.blochKato_ext_all
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T22:07:10.436537+00:00
-- url     : https://prove2.me/theorems/934ffca4-0624-4f50-91f1-69e4721aab42
-- title:
--   Ext Crys Crit: bloch Kato ext all
-- statement:
--   The Ext Crys Crit construction uses the bloch Kato ext all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BlochKatoCrystallineExtensionCriterion.lean#L46-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BlochKatoCrystallineExtensionCriterion.lean#L46-L53

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_5f.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoboundaryIffIsCrys
import Definitions.hex_4c.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoCrystallineExtensionCriterion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory GlobalTheory.ExtCrysCrit

theorem GlobalTheory.ExtCrysCrit.blochKato_ext_all : ∀ D : D7, Formalism.MainNotions.RamifiedCoefficientChains.adm15 D := by sorry
