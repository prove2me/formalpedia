-- Prove2me | Theorems.hex_86.hex_36.Thm_GlobalTheory_MoyalTheta_orthogonality
-- name    : GlobalTheory.MoyalTheta.orthogonality
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T04:27:31.771+00:00
-- url     : https://prove2.me/theorems/8636f120-debe-522f-86f0-b2a56238ac3a
-- title:
--   Moyal Theta: orthogonality
-- statement:
--   The Moyal Theta construction uses the orthogonality property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MoyalOrthogonalityHeisenbergThetaFunctions.lean#L25-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MoyalOrthogonalityHeisenbergThetaFunctions.lean#L25-L75

import Mathlib
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PartFixed
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_0b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaSquareIntegrable
import Definitions.hex_28.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierInversionZeroCompactQuotient
import Definitions.hex_ee.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisThetaLaws
import Definitions.hex_11.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaMatrixCoeffEqZeroUnlessOrthogonalLevelStatement
import Definitions.hex_54.hex_27.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaMatrixCoeffPolynomialDecayRealDirectionsStatement
import Definitions.hex_56.hex_74.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RationalTranslateSumBoundedRapidDecayStatement
import Definitions.hex_58.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierInversionThetaMatrixCoeffRationalTranslatStatement
import Definitions.hex_9c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousThetaMatrixCoeffHeisenbergTranslateStatement
import Definitions.hex_f2.hex_26.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableOfTsumTranslateNormLeStatement
import Definitions.hex_cd.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnfoldIntegralFundamentalDomainStatement
import Definitions.hex_30.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MoyalOrthogonalityHeisenbergThetaFunctions
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Asc
open GlobalTheory GlobalTheory.MoyalTheta

theorem GlobalTheory.MoyalTheta.orthogonality : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ), IsStdChar D ψ (-1) → ∀ (S T : HSp D) (v : VolM D T.rank S.rank) f f₀, IsThetaFunO ψ S T f → IsThetaFunO ψ S T f₀ → Integrable (fun w => thPair v.μ v.𝓕 f (heisO ψ S T w f₀)) v.μ ∧ ∀ x, ∫ w, thPair v.μ v.𝓕 f (heisO ψ S T w f₀) * heisO ψ S T w f₀ x ∂v.μ = thPair v.μ v.𝓕 f₀ f₀ * f x := by sorry
