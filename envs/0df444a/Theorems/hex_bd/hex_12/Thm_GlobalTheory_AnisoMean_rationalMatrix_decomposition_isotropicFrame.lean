-- Prove2me | Theorems.hex_bd.hex_12.Thm_GlobalTheory_AnisoMean_rationalMatrix_decomposition_isotropicFrame
-- name    : GlobalTheory.AnisoMean.rationalMatrix_decomposition_isotropicFrame
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:20:27.496175+00:00
-- url     : https://prove2.me/theorems/bd12674e-5a3f-5f8a-b58b-46eb37368c37
-- title:
--   Aniso Mean: rational Matrix decomposition isotropic Frame
-- statement:
--   The Aniso Mean construction uses the rational Matrix decomposition isotropic Frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AnisotropicTermsMeanZeroUnipotentRadical.lean#L276-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AnisotropicTermsMeanZeroUnipotentRadical.lean#L276-L289

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_15.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittTowerRestrictionUnipotentRadicalInvariantStatement
import Definitions.hex_3c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictIsotropicQuotientWittTowerPropertieStatement
import Definitions.hex_bb.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulEqZeroOfInf
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasDerivAtZeroAndIsTheta
import Definitions.hex_10.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EmbeddingXiZeroNeZero
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_bb.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AnisotropicTermsMeanZeroUnipotentRadical
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
open scoped Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AnisoMean
variable {D : D7}
local infixl:70 " ⬝ " => HMul.hMul
local notation "𝕚⟨" M "⟩" => (Matrix.map M (incA D) : Matrix _ _ (AE D))

theorem GlobalTheory.AnisoMean.rationalMatrix_decomposition_isotropicFrame {N n' r w : ℕ} (C C' : Matrix (Fin N) (Fin r) D.host.E)
    (B : Matrix (Fin N) (Fin n') D.host.E) (P' P : Matrix (Fin r) (Fin N) D.host.E)
    (R : Matrix (Fin n') (Fin N) D.host.E) (hE : C * P' + (B * R + C' * P) = 1)
    (y : Matrix (Fin w) (Fin r) D.host.E) (g : Matrix (Fin N) (Fin N) (AE D))
    (hfix : g ⬝ 𝕚⟨C⟩ = 𝕚⟨C⟩) (u : Matrix (Fin N) (Fin N) D.host.E) (hu : g = 𝕚⟨u⟩) :
    𝕚⟨y * P'⟩ ⬝ g = 𝕚⟨y * P'⟩ + 𝕚⟨y * P' * (u - 1) * B⟩ ⬝ 𝕚⟨R⟩ + 𝕚⟨y * P' * (u - 1) * C'⟩ ⬝ 𝕚⟨P⟩ := by sorry
