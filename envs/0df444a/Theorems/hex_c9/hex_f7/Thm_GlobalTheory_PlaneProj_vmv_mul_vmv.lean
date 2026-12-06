-- Prove2me | Theorems.hex_c9.hex_f7.Thm_GlobalTheory_PlaneProj_vmv_mul_vmv
-- name    : GlobalTheory.PlaneProj.vmv_mul_vmv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:50:23.6617+00:00
-- url     : https://prove2.me/theorems/c9f7f001-c4ef-5f1a-b2bd-db1d16600a20
-- title:
--   Plane Proj: vmv mul vmv
-- statement:
--   The Plane Proj construction uses the vmv mul vmv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentStabilizerLeviDecomposition.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentStabilizerLeviDecomposition.lean#L23-L25

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_a4.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameDualGram
import Definitions.hex_39.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentStabilizerLeviDecomposition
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
open GlobalTheory GlobalTheory.PlaneProj
open Matrix
variable {A : Type} [CommRing A] {m n k : Type} [Fintype m] [Fintype n] [Fintype k]

theorem GlobalTheory.PlaneProj.vmv_mul_vmv (a : m → A) (b : n → A) (u : n → A) (w : k → A) :
    vecMulVec a b * vecMulVec u w = (b ⬝ᵥ u) • vecMulVec a w := by sorry
