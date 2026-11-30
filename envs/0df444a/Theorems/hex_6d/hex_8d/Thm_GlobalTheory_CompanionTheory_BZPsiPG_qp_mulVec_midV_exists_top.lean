-- Prove2me | Theorems.hex_6d.hex_8d.Thm_GlobalTheory_CompanionTheory_BZPsiPG_qp_mulVec_midV_exists_top
-- name    : GlobalTheory.CompanionTheory.BZPsiPG.qp_mulVec_midV_exists_top
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:24:47.076315+00:00
-- url     : https://prove2.me/theorems/6d8d9d1d-729b-513f-8bed-fed89f4c683e
-- title:
--   BZPsi PG: qp mul Vec mid V exists top
-- statement:
--   The BZPsi PG construction uses the qp mul Vec mid V exists top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MulVecMidBlockDecomp.lean#L9-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MulVecMidBlockDecomp.lean#L9-L22

import Mathlib
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUMOfMem
import Definitions.hex_ff.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulVecMidBlockDecomp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.Rodier GlobalTheory.CompanionTheory.BZPsiPG
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPsiPG

theorem GlobalTheory.CompanionTheory.BZPsiPG.qp_mulVec_midV_exists_top (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (i t : ℕ) (q : Qp k i t) (v : Fin t → k) :
    ∃ x : Fin i → k, ((q : GL (Fin (i + t)) k) : Matrix (Fin (i + t)) (Fin (i + t)) k).mulVec (midV k i t v) =
      topV k i t x + midV k i t ((((qBlocks k i t q).2 : GL (Fin t) k) : Matrix (Fin t) (Fin t) k).mulVec v) := by sorry
