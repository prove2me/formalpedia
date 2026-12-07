-- Prove2me | Theorems.hex_b0.hex_b2.Thm_GlobalTheory_DoubledPlaneEmb_extM_dbl_fromRows
-- name    : GlobalTheory.DoubledPlaneEmb.extM_dbl_fromRows
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:31:29.987402+00:00
-- url     : https://prove2.me/theorems/b0b2e57f-cb65-5c34-bfde-d42601f64060
-- title:
--   Doubled Plane Emb: ext M dbl from Rows
-- statement:
--   The Doubled Plane Emb construction uses the ext M dbl from Rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatBoundTuple.lean#L385-L405
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatBoundTuple.lean#L385-L405

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_5b.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsDblOf
import Definitions.hex_6a.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatBoundTuple
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks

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

theorem GlobalTheory.DoubledPlaneEmb.extM_dbl_fromRows (hQ : Q * ι = 1) {Ua Ub : Matrix m m A} (ha : Q * Ua = Q) (hb : Q * Ub = Q)
    (ha' : Ua * ι = ι) (hb' : Ub * ι = ι) (P : Matrix (k ⊕ k) (k ⊕ k) A) (t : Matrix k k A)
    (hP : P * (fromRows 1 1 : Matrix (k ⊕ k) k A) = fromRows 1 1 * t) :
    extM (fromBlocks ι 0 0 ι) (fromBlocks Q 0 0 Q) P * fromRows Ua Ub = fromRows Ua Ub * extM ι Q t := by sorry
