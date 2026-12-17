-- Prove2me | Theorems.hex_83.hex_bd.Thm_GlobalTheory_CokerProj_projective_baseChange_iff
-- name    : GlobalTheory.CokerProj.projective_baseChange_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:07:44.120061+00:00
-- url     : https://prove2.me/theorems/83bd9e5f-9cbf-5996-986d-d6d716212f5e
-- title:
--   Coker Proj: projective base Change iff
-- statement:
--   The Coker Proj construction uses the projective base Change iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveBaseChangeIff.lean#L45-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveBaseChangeIff.lean#L45-L75

import Mathlib
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingRChain
import Definitions.hex_0e.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveBaseChangeIff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.RingChain GlobalTheory.PerfdLat
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.CokerProj

theorem GlobalTheory.CokerProj.projective_baseChange_iff (A S : Type) [CommRing A] [CommRing S] [Algebra A S] (m r : ℕ)
    (R : Matrix (Fin m) (Fin r) A) :
    Module.Projective S (S ⊗[A] ((Fin m → A) ⧸ LinearMap.range (Matrix.mulVecLin R))) ↔
      ∃ W : Matrix (Fin r) (Fin m) S,
        R.map (algebraMap A S) * W * R.map (algebraMap A S) = R.map (algebraMap A S) := by sorry
