-- Prove2me | Theorems.hex_c9.hex_92.Thm_P2M_GlobalTheory_DoubledPlaneEmb_mul_vecMulVec__e03458c67f6e
-- name    : P2M_GlobalTheory_DoubledPlaneEmb_mul_vecMulVec__e03458c67f6e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T00:37:59.149269+00:00
-- url     : https://prove2.me/theorems/c9923ea6-d483-54ee-9968-b0d7c3d42832
-- title:
--   P2 M Global Theory Doubled Plane Emb mul vec Mul Vec  e03458c67f6e: P2 M Global Theory Doubled Plane Emb mul vec Mul Vec  e03458c67f6e
-- statement:
--   The P2 M Global Theory Doubled Plane Emb mul vec Mul Vec  e03458c67f6e construction uses the P2 M Global Theory Doubled Plane Emb mul vec Mul Vec  e03458c67f6e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatBoundTuple.lean#L372-L374
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatBoundTuple.lean#L372-L374

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_5b.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsDblOf
import Definitions.hex_6a.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatBoundTuple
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.MixXChar
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.DoubledPlaneEmb
open Matrix
variable {A : Type} [CommRing A] {m k : Type} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
  {ι : Matrix m k A} {Q : Matrix k m A}

theorem P2M_GlobalTheory_DoubledPlaneEmb_mul_vecMulVec__e03458c67f6e {a b : Type} [Fintype b] (M : Matrix a b A) (u : b → A) (v : k → A) :
    M * vecMulVec u v = vecMulVec (M *ᵥ u) v := by sorry

alias «GlobalTheory».«DoubledPlaneEmb».«mul_vecMulVec'» := P2M_GlobalTheory_DoubledPlaneEmb_mul_vecMulVec__e03458c67f6e
