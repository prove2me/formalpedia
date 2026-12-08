-- Prove2me | Theorems.hex_81.hex_1a.Thm_GlobalTheory_ThK_DescB_FinKMatch_det_ne_zero_of_hasSig
-- name    : GlobalTheory.ThK.DescB.FinKMatch.det_ne_zero_of_hasSig
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T04:30:42.709492+00:00
-- url     : https://prove2.me/theorems/811abcd5-a98e-59de-8c48-3e06d37283aa
-- title:
--   Fin KMatch: det ne zero of has Sig
-- statement:
--   The Fin KMatch construction uses the det ne zero of has Sig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedPolynomialFiniteCompactStable.lean#L21-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedPolynomialFiniteCompactStable.lean#L21-L35

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_0e.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneSchwartzPairingSymmetric
import Definitions.hex_42.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactUnitaryPreservesPolynomialFock
import Definitions.hex_d7.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactUnitaryPreservesPolynomialFockStatement
import Definitions.hex_35.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerSkewPlaneUniqueDual
import Definitions.hex_20.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPolynomialFiniteCompactStable
import Theorems.hex_28.hex_be.Thm_GlobalTheory_InertSelfDual_det_ne_zero_of_hasSig
import Theorems.hex_de.hex_2a.Thm_GlobalTheory_LagrCoord_det_ne_zero_of_hasSig
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_dd.hex_df.Thm_GlobalTheory_SkewToHerm_det_ne_zero_of_hasSig
import Theorems.hex_ee.hex_f5.Thm_GlobalTheory_WeilSchrodingerHerm_det_ne_zero_of_hasSig
import Theorems.hex_3b.hex_dc.Thm_GlobalTheory_det_ne_zero_of_hasSig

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.DescB.FinKMatch
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {B : Base F E} {a a' : ℕ} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}
  {R : RealMaps F a a'} {Rf : FinMaps F a a'}

theorem GlobalTheory.ThK.DescB.FinKMatch.det_ne_zero_of_hasSig {n r s : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (h : HasSig M r s) : M.det ≠ 0 := by sorry
