-- Prove2me | Theorems.hex_db.hex_52.Thm_PositivityTheory_KB_BlockInvariants_ev_blk
-- name    : PositivityTheory.KB.BlockInvariants.ev_blk
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:25:42.153701+00:00
-- url     : https://prove2.me/theorems/db528305-c4f9-5eda-9629-4cb23f760ae3
-- title:
--   Block Invariants: ev blk
-- statement:
--   The Block Invariants construction uses the ev blk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/SinvOfSwt.lean#L28-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/SinvOfSwt.lean#L28-L41

import Definitions.hex_e5.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PStab
import Definitions.hex_6e.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_SimplexCompact
import Definitions.hex_ca.hex_fd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SBStar
import Definitions.hex_e5.hex_1c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_SinvOfSwt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockInvariants
variable {L : Type} [Field L] [NumberField L]

theorem PositivityTheory.KB.BlockInvariants.ev_blk (hT : TBlk) {d n q : ℕ} (ω : Form (HS L (d * n)) q) (z : Chn (Gm L n) q) :
    ev (emb L (d * n)) (intP ω) (one L (d * n)) (cmap (psi (𝓞 L) d n) q z) =
      ev (emb L n) (intP (pullF ω (blkL d n) 0)) (one L n) z := by sorry
