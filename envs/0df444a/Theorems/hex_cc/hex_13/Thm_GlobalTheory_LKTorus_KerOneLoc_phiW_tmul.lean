-- Prove2me | Theorems.hex_cc.hex_13.Thm_GlobalTheory_LKTorus_KerOneLoc_phiW_tmul
-- name    : GlobalTheory.LKTorus.KerOneLoc.phiW_tmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T11:18:06.701607+00:00
-- url     : https://prove2.me/theorems/cc13ab13-d4c8-5105-b484-cc39ffa9ead6
-- title:
--   Ker One Loc: phi W tmul
-- statement:
--   The Ker One Loc construction uses the phi W tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalH1TrivialIffRationalNorm.lean#L102-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalH1TrivialIffRationalNorm.lean#L102-L104

import Mathlib
import Definitions.hex_a2.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromKSurjective
import Definitions.hex_53.hex_37.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_GalUnitary
import Definitions.hex_6f.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_BcDefs
import Definitions.hex_97.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AlgebraMapMemMaximalRealSubfieldIff
import Definitions.hex_74.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsSqrtTotallyNegative
import Definitions.hex_92.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsSquareOneAddFourMul
import Definitions.hex_0d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValuationComplexConjOfNotSplit
import Definitions.hex_20.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsUnramifiedAtOfIsSplitAt
import Definitions.hex_28.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnramifiedAdjoinSqrtOfNotMem
import Definitions.hex_1d.hex_d4.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Finite
import Definitions.hex_85.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalH1TrivialIffRationalNorm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped TensorProduct
open GlobalTheory GlobalTheory.LKTorus GlobalTheory.LKTorus.KerOneLoc
open GroundTheory.Global.SemiLocal
attribute [local instance 2000] IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion
variable {K : Type} [Field K] [NumberField K] (p : ℕ) [hp : Fact p.Prime]

theorem GlobalTheory.LKTorus.KerOneLoc.phiW_tmul (w : HeightOneSpectrum (𝓞 K)) [w.asIdeal.LiesOver (vP p).asIdeal]
    (s : ℚ_[p]) (x : K) : phiW p w (s ⊗ₜ x) = iotaW p w s * algebraMap K (w.adicCompletion K) x := by sorry
