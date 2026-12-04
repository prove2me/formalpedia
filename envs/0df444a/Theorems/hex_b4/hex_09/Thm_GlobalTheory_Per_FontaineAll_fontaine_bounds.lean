-- Prove2me | Theorems.hex_b4.hex_09.Thm_GlobalTheory_Per_FontaineAll_fontaine_bounds
-- name    : GlobalTheory.Per.FontaineAll.fontaine_bounds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T16:11:08.033483+00:00
-- url     : https://prove2.me/theorems/b40941e7-df0c-5cbf-a7f0-a8a9947019d6
-- title:
--   Fontaine All: fontaine bounds
-- statement:
--   The Fontaine All construction uses the fontaine bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FontaineBoundsCrystallineDeRhamAll.lean#L49-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FontaineBoundsCrystallineDeRhamAll.lean#L49-L50

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_1b.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineInequalityDcrisFiniteConcreteRings
import Definitions.hex_b7.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConcretePeriodDeRhamModuleFinrankLe
import Definitions.hex_43.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDeRhamOfIsCrystallineSpan
import Definitions.hex_dc.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankPeriodFunctorCoeffBaseChangeStatement
import Definitions.hex_ea.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinExtEmbeddingSplittingStatement
import Definitions.hex_cd.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineBoundsCrystallineDeRhamAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open GlobalTheory GlobalTheory.Per GlobalTheory.Per.FontaineAll

theorem GlobalTheory.Per.FontaineAll.fontaine_bounds : ∀ D : D7, Formalism.MainNotions.LocalSituation.adm7 D := by sorry
