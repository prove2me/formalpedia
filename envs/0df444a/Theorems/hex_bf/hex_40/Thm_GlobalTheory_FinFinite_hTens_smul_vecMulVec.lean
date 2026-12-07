-- Prove2me | Theorems.hex_bf.hex_40.Thm_GlobalTheory_FinFinite_hTens_smul_vecMulVec
-- name    : GlobalTheory.FinFinite.hTens_smul_vecMulVec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:19:37.43387+00:00
-- url     : https://prove2.me/theorems/bf4093a5-c845-521e-a2be-53d820ff7156
-- title:
--   Fin Finite: h Tens smul vec Mul Vec
-- statement:
--   The Fin Finite construction uses the h Tens smul vec Mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawTypeASchwartzTripleSecond.lean#L83-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawTypeASchwartzTripleSecond.lean#L83-L100

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DecayNonneg
import Definitions.hex_46.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HTensEqZero
import Definitions.hex_32.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticFormBlockVanishing
import Definitions.hex_90.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeASchwartzTripleSecond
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
open GlobalTheory GlobalTheory.FinFinite
open GlobalTheory.HeisSchA
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem GlobalTheory.FinFinite.hTens_smul_vecMulVec {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (c : A →ₐ[R] A)
    {α β : Type} [Fintype α] [Fintype β] (JA : Matrix α α A) (JB : Matrix β β A)
    (a a' : A) (u : α → A) (v : β → A) (h : ∑ i, ∑ k, u i * (JA i k * c (u k)) = 0) :
    hTens c JA JB (a • Matrix.vecMulVec u v) (a' • Matrix.vecMulVec u v) = 0 := by sorry
