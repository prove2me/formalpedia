-- Prove2me | Theorems.hex_b4.hex_8c.Thm_P2M_GlobalTheory_UnipComm_sesq_sub_left__ea6af09c4155
-- name    : P2M_GlobalTheory_UnipComm_sesq_sub_left__ea6af09c4155
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:31:22.05082+00:00
-- url     : https://prove2.me/theorems/b48c5477-184c-5479-8bcb-e4b67f3488bc
-- title:
--   P2 M Global Theory Unip Comm sesq sub left  ea6af09c4155: P2 M Global Theory Unip Comm sesq sub left  ea6af09c4155
-- statement:
--   The P2 M Global Theory Unip Comm sesq sub left  ea6af09c4155 construction uses the P2 M Global Theory Unip Comm sesq sub left  ea6af09c4155 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterMultiplicativeStabilizer.lean#L77-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterMultiplicativeStabilizer.lean#L77-L78

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_38.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipLeStabP
import Definitions.hex_7a.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPlanePairOfPair
import Definitions.hex_4c.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviTorusHyperbolicPairStatement
import Definitions.hex_76.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterMultiplicativeStabilizer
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.UnipComm
open Matrix GlobalTheory.LeviTorusExists
variable {R : Type} [CommRing R] {d d₁ : ℕ} {c : R →+* R} {j : Matrix (Fin d) (Fin d) R}

theorem P2M_GlobalTheory_UnipComm_sesq_sub_left__ea6af09c4155 (u u' w : Fin d → R) : sesq c j (u - u') w = sesq c j u w - sesq c j u' w := by sorry

alias «GlobalTheory».«UnipComm».«sesq_sub_left'» := P2M_GlobalTheory_UnipComm_sesq_sub_left__ea6af09c4155
