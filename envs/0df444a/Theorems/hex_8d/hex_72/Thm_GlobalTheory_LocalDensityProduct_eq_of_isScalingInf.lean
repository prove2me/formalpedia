-- Prove2me | Theorems.hex_8d.hex_72.Thm_GlobalTheory_LocalDensityProduct_eq_of_isScalingInf
-- name    : GlobalTheory.LocalDensityProduct.eq_of_isScalingInf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:41:24.87818+00:00
-- url     : https://prove2.me/theorems/8d722a29-cc3e-5c0d-aa7c-520e00802d0e
-- title:
--   Local Density Product: eq of is Scaling Inf
-- statement:
--   The Local Density Product construction uses the eq of is Scaling Inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ProductLocalDensitiesAdeleCharacter.lean#L165-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ProductLocalDensitiesAdeleCharacter.lean#L165-L177

import Mathlib
import Definitions.hex_c9.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LocalDualIndex
import Definitions.hex_03.hex_90.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsAdicCompleteAndCardQuotientAdicCompletionInteg
import Definitions.hex_1e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableAbsNormInvSq
import Definitions.hex_bc.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueIsStdChar
import Definitions.hex_18.hex_76.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUniqueIsStandardAdeleCharUnramifiedCMBaseStatement
import Definitions.hex_b6.hex_58.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DualLatticeDifferentIndexStatement
import Definitions.hex_19.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FinprodLocalDifferentIdealNormEqDiscrStatement
import Definitions.hex_0e.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsEqStandardAdeleCharRationalDilateStatement
import Definitions.hex_bb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HasProdQuadExtLocalEulerFactorInvInvStatement
import Definitions.hex_24.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ProductLocalDensitiesAdeleCharacter
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.LocalDualIndex
noncomputable section
open GlobalTheory GlobalTheory.LocalDensityProduct
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.LocalDensityProduct.eq_of_isScalingInf {ψ₀ ψ : AddChar (AF F) ℂ} (h₀ : IsStdChar F ψ₀) (hψ : IsCharAF F ψ)
    {a : F} (ha : a ≠ 0) (hs : IsScalingInf F ψ a) (x : AF F) :
    ψ x = ψ₀ (algebraMap F (AF F) a * x) := by sorry
