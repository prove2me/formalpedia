-- Prove2me | Theorems.hex_95.hex_db.Thm_GlobalTheory_ConeSmallMidJB_dot_ne_zero_of_hasSig_pos
-- name    : GlobalTheory.ConeSmallMidJB.dot_ne_zero_of_hasSig_pos
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:31:35.434909+00:00
-- url     : https://prove2.me/theorems/95db0f1e-40a3-518a-b6d9-25530204bcea
-- title:
--   Cone Small Mid JB: dot ne zero of has Sig pos
-- statement:
--   The Cone Small Mid JB construction uses the dot ne zero of has Sig pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicVectorReductionTriple.lean#L23-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicVectorReductionTriple.lean#L23-L44

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_6b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCtIntSub
import Definitions.hex_f9.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DisjointLineMid
import Definitions.hex_48.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NeOfReNe
import Definitions.hex_e3.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsShear
import Definitions.hex_77.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTowerPropertiesStatement
import Definitions.hex_c0.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicVectorReductionTriple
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
open GlobalTheory.ConeSmallMidJB
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.ConeSmallMidJB

theorem GlobalTheory.ConeSmallMidJB.dot_ne_zero_of_hasSig_pos {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (h : HasSig M n 0)
    (x : Fin n → ℂ) (hx : x ≠ 0) : x ⬝ᵥ M *ᵥ star x ≠ 0 := by sorry
