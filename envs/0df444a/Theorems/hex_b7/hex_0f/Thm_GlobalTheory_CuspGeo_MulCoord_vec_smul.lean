-- Prove2me | Theorems.hex_b7.hex_0f.Thm_GlobalTheory_CuspGeo_MulCoord_vec_smul
-- name    : GlobalTheory.CuspGeo.MulCoord.vec_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:39:36.85913+00:00
-- url     : https://prove2.me/theorems/b70f0e3b-db36-5d18-87e1-4d66b21cdf75
-- title:
--   Mul Coord: vec smul
-- statement:
--   The Mul Coord construction uses the vec smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MulMatTranspose.lean#L34-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MulMatTranspose.lean#L34-L38

import Definitions.hex_e9.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsRealCoord
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_18.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MulMatTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Formalism.MainNotions.S GlobalTheory.CuspGeo GlobalTheory.ClassFin
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.CuspGeo GlobalTheory.CuspGeo.MulCoord
variable (I : AutInst)

theorem GlobalTheory.CuspGeo.MulCoord.vec_smul (y : I.Ginf) (a : I.E) (u : Fin I.n → I.E) (v : InfinitePlace I.F) :
    vec I y (a • u) v = I.φ v a • vec I y u v := by sorry
