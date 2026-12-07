-- Prove2me | Theorems.hex_ce.hex_a1.Thm_GlobalTheory_CompanionTheory_GlobalWhittakerPsi_unipotent_mul_val_real
-- name    : GlobalTheory.CompanionTheory.GlobalWhittakerPsi.unipotent_mul_val_real
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:24:03.413477+00:00
-- url     : https://prove2.me/theorems/cea1ea0f-7753-5f08-bae3-e5f096f6e9f6
-- title:
--   Global Whittaker Psi: unipotent mul val real
-- statement:
--   The Global Whittaker Psi construction uses the unipotent mul val real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GlobalWhittakerUnipotentCharacter.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GlobalWhittakerUnipotentCharacter.lean#L25-L28

import Mathlib
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_1c.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilAdditiveCharacterHypothesis
import Definitions.hex_5c.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitAdditiveCharacterHypothesis
import Definitions.hex_2b.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedThetaSpherical
import Definitions.hex_22.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NontrivialGaloisPlaceDegreeTwo
import Definitions.hex_01.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFinsetFinAtMemIntegralGL
import Definitions.hex_c3.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentIdealRat
import Definitions.hex_70.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SummableUnitBounds_SBoundOf
import Definitions.hex_47.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorizationPureIntegrand
import Definitions.hex_e4.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalWhittakerUnipotentCharacter
import Theorems.hex_ab.hex_10.Thm_GlobalTheory_CompanionTheory_WeilPsi_unipotent_mul_val_real
import Theorems.hex_2b.hex_2f.Thm_GlobalTheory_CompanionTheory_WeilSplit_Uni_unipotent_mul_val_real

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open GroundTheory.Global.AdicLiesOver
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GlobalWhittakerPsi

theorem GlobalTheory.CompanionTheory.GlobalWhittakerPsi.unipotent_mul_val_real (x : ℝ) (g : GL (Fin 2) ℝ) :
    (uni2 x * g).val = !![g.val 0 0 + x * g.val 1 0, g.val 0 1 + x * g.val 1 1; g.val 1 0, g.val 1 1] := by sorry
