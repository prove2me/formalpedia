-- Prove2me | Theorems.hex_a0.hex_97.Thm_GlobalTheory_CompanionTheory_KOneReps_count_gen_self
-- name    : GlobalTheory.CompanionTheory.KOneReps.count_gen_self
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:58:01.729568+00:00
-- url     : https://prove2.me/theorems/a0977f59-1ded-5685-9dc9-5299ff941033
-- title:
--   KOne Reps: count gen self
-- statement:
--   The KOne Reps construction uses the count gen self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsRepresentativesForAdmissibleData.lean#L288-L304
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsRepresentativesForAdmissibleData.lean#L288-L304

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_99.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LFunctionEquationGlobal
import Definitions.hex_77.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitPlaceDegreeOneEmbedding
import Definitions.hex_db.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralBasisLocalIntegrality
import Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNumeratorIdealOfAntiInvariantDivisor
import Definitions.hex_e4.hex_27.Def_GroundTheory_HeightsAndTheta_Theta_AlgebraicHecke_Characters
import Definitions.hex_55.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRepresentativesForAdmissibleData
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen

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
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.FexTheta
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KOneReps
variable {K : Type} [Field K] [NumberField K]
open scoped nonZeroDivisors
variable {c : HeckeCharacter K} {v : Pl}

theorem GlobalTheory.CompanionTheory.KOneReps.count_gen_self (L : LM c v) (hok : L.ok) (hs : L.IsSp) :
    FractionalIdeal.count K (p1 L) (gen L : FractionalIdeal (𝓞 K)⁰ K) = 1 := by sorry
