-- Prove2me | Theorems.hex_62.hex_d5.Thm_Young_Hybrid_LFunctionTrivChar_line_ne_one
-- name    : Young.Hybrid.LFunctionTrivChar_line_ne_one
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:52:48.907966+00:00
-- url     : https://prove2.me/theorems/62d507bd-34ac-5a16-a229-f52e61613b8a
-- title:
--   Lemma LFunctionTrivChar_line_ne_one (module SepLine)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem LFunctionTrivChar_line_ne_one {ε : ℝ} (hε2 : ε < 1 / 2) (y : ℝ) :
--       2 * (1 - lineS ε y) ≠ 1
--   ```
--
--   It is used in the proofs of `Young.Hybrid.e2Int_sep`, `Young.Hybrid.norm_dualFac0_one_sub_le`, `Young.Hybrid.norm_zeta_line_le`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `SepLine`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/SepLine.lean#L75-L79

import Definitions.hex_47.hex_ec.Def_Young_Hybrid_DualExpand
import Definitions.hex_26.hex_2b.Def_Young_Hybrid_DualMobius
import Definitions.hex_9f.hex_8c.Def_Young_Hybrid_DualShift
import Definitions.hex_d8.hex_6e.Def_Young_Hybrid_DualSum
import Definitions.hex_64.hex_88.Def_Young_Hybrid_ElemMellin
import Definitions.hex_31.hex_e1.Def_Young_Hybrid_FEPair
import Definitions.hex_94.hex_be.Def_Young_Hybrid_GammaDeriv
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_3a.hex_80.Def_Young_Hybrid_PairSplit
import Definitions.hex_df.hex_77.Def_Young_Hybrid_SepLine
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open Complex MeasureTheory
open Young
open Young.Hybrid

theorem Young.Hybrid.LFunctionTrivChar_line_ne_one {ε : ℝ} (hε2 : ε < 1 / 2) (y : ℝ) :
    2 * (1 - lineS ε y) ≠ 1 := by sorry
