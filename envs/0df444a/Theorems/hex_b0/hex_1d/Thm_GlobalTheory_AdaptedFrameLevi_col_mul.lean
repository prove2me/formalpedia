-- Prove2me | Theorems.hex_b0.hex_1d.Thm_GlobalTheory_AdaptedFrameLevi_col_mul
-- name    : GlobalTheory.AdaptedFrameLevi.col_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T21:27:28.807929+00:00
-- url     : https://prove2.me/theorems/b01d49a1-318c-5c98-ad70-fdd2b4c9eebc
-- title:
--   Adapted Frame Levi: col mul
-- statement:
--   The Adapted Frame Levi construction uses the col mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedRealLineThird.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedRealLineThird.lean#L20-L22

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_56.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdaptedFrame
import Definitions.hex_10.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemTensSpan
import Definitions.hex_62.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfiniteCompactLeviLift
import Definitions.hex_78.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalCompactOneParameterLinesOfLieLines
import Definitions.hex_2d.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdeleWithArchimedeanComponents
import Definitions.hex_e7.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedRealLineThird
import Theorems.hex_cf.hex_bb.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_col_mul
import Theorems.hex_67.hex_ab.Thm_GlobalTheory_PerMove_col_mul
import Theorems.hex_f7.hex_0f.Thm_ReciprocityTheory_ChartRestriction_G_FD_AdmissibleHermitianColumns_col_mul
import Theorems.hex_63.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_col_mul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.AdaptedFrameLevi
open Matrix

theorem GlobalTheory.AdaptedFrameLevi.col_mul {R ι : Type} [CommRing R] [Fintype ι] {d : ℕ} (M : Matrix (Fin d) (Fin d) R) (C : Matrix (Fin d) ι R)
    (i : Fin d) (a : ι) : (M * C) i a = (M *ᵥ fun j => C j a) i := by sorry
