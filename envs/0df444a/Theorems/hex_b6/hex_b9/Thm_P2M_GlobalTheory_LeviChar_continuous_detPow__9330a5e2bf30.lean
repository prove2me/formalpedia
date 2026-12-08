-- Prove2me | Theorems.hex_b6.hex_b9.Thm_P2M_GlobalTheory_LeviChar_continuous_detPow__9330a5e2bf30
-- name    : P2M_GlobalTheory_LeviChar_continuous_detPow__9330a5e2bf30
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T22:13:52.384412+00:00
-- url     : https://prove2.me/theorems/b6b93aac-3d37-5f82-b5fd-98650412cd28
-- title:
--   P2 M Global Theory Levi Char continuous det Pow  9330a5e2bf30: P2 M Global Theory Levi Char continuous det Pow  9330a5e2bf30
-- statement:
--   The P2 M Global Theory Levi Char continuous det Pow  9330a5e2bf30 construction uses the P2 M Global Theory Levi Char continuous det Pow  9330a5e2bf30 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LeviFactorScalarsAutomorphicCharacters.lean#L36-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LeviFactorScalarsAutomorphicCharacters.lean#L36-L42

import Mathlib
import Definitions.hex_02.hex_89.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CompatibleThetaRestrictions
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_c1.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittDecompSymplInclIsotropicInclAnisotropic
import Definitions.hex_60.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictionWittTowerIntertwinesLeviWeilRepStatement
import Definitions.hex_f9.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsWittDecompositionIsotropicSplitUnipotentStatement
import Definitions.hex_15.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittTowerRestrictionUnipotentRadicalInvariantStatement
import Definitions.hex_75.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictIsotropicQuotientWittTowerPropertie
import Definitions.hex_31.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictIsotropicIndepCovolumeMeasureStatement
import Definitions.hex_dd.hex_10.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictionInvariantRationalLeviGLStatement
import Definitions.hex_00.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RationalUnitaryActsOnThetaRestrictionSmallerStatement
import Definitions.hex_b4.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousRestrictedWeilFirstFactorApplyStatement
import Definitions.hex_ff.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviFactorScalarsAutomorphicCharacters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LeviChar
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition

theorem P2M_GlobalTheory_LeviChar_continuous_detPow__9330a5e2bf30 {D : D7} {r : ℕ} (n : ℕ) :
    Continuous fun a : GL (Fin r) (AE D) => GlobalTheory.IndefiniteRowSideFullHecke.WittDecompositions.detPow a n := by sorry

alias «GlobalTheory».«LeviChar».«continuous_detPow'» := P2M_GlobalTheory_LeviChar_continuous_detPow__9330a5e2bf30
