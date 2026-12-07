-- Prove2me | Theorems.hex_5f.hex_2c.Thm_GlobalTheory_ArchSchB_CoisoS_nondeg
-- name    : GlobalTheory.ArchSchB.CoisoS.nondeg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:59:25.911735+00:00
-- url     : https://prove2.me/theorems/5f2cf0b3-a25e-51d1-a859-2df7264fa147
-- title:
--   Coiso S: nondeg
-- statement:
--   The Coiso S construction uses the nondeg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubleAdaptedLagrangianIntersect.lean#L40-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubleAdaptedLagrangianIntersect.lean#L40-L66

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRel
import Definitions.hex_45.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPApply
import Definitions.hex_3c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AtVecMulVecRight
import Definitions.hex_bc.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianSetAdditiveSubgroup
import Definitions.hex_d8.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviMapPreservesRationalPoints
import Definitions.hex_86.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianDeterminantNeZero
import Definitions.hex_d0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrAEMixedNondeg
import Definitions.hex_80.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfTraceOrth
import Definitions.hex_ed.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumThreeComm
import Definitions.hex_2b.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HTensEqTrace
import Definitions.hex_dd.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HTensVmvLeft
import Definitions.hex_78.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdaptedMatrixDecompositionStatement
import Definitions.hex_9a.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticPairingAdaptedFormulaStatement
import Definitions.hex_cc.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianSkewAdaptedPairingStatement
import Definitions.hex_aa.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianSkewAdaptedPairingSecondStatement
import Definitions.hex_16.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubleAdaptedLagrangianIntersect
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ArchSch GlobalTheory.ArchSchB
noncomputable section
open GlobalTheory GlobalTheory.ArchSchB GlobalTheory.ArchSchB.CoisoS

theorem GlobalTheory.ArchSchB.CoisoS.nondeg : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    {n : ℕ} (J : Matrix (Fin n) (Fin n) E), J.det ≠ 0 → ∀ b : Fin n → AE F E, At (evI F) b →
    (∀ c : Fin n → AE F E, At (evI F) c → Algebra.trace ℝ (mixedEmbedding.mixedSpace F)
      (evI F (Algebra.trace (AF F) (AE F E) (b ⬝ᵥ (incM F J *ᵥ fun k => cA σ (c k))))) = 0) → b = 0 := by sorry
