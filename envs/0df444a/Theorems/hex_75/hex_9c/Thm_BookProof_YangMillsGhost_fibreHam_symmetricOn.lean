-- Prove2me | Theorems.hex_75.hex_9c.Thm_BookProof_YangMillsGhost_fibreHam_symmetricOn
-- name    : BookProof.YangMillsGhost.fibreHam_symmetricOn
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-09-18T01:14:19.19839+00:00
-- url     : https://prove2.me/theorems/759ce9a4-bc96-4f0e-b829-15e25358d8eb
-- title:
--   The Lean 4 theorem `fibreHam_symmetricOn` in the `ChapterYangMillsGhostSector` chapter of the timepiece formalization
-- statement:
--   The Lean 4 theorem `fibreHam_symmetricOn` in the `ChapterYangMillsGhostSector` chapter of the timepiece formalization.
-- source:
--   https://github.com/leonardopedro/timepiece/blob/61595bc/BookProof/ChapterYangMillsGhostSector.lean

import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_55.hex_56.Def_ChapterYangMillsAbelianEsa
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
-- Generated from ChapterYangMillsGhostSector.lean — theorem BookProof.YangMillsGhost.fibreHam_symmetricOn
import Mathlib
import Definitions.hex_77.hex_e3.Def_ChapterYangMillsGhostSector
import Definitions.hex_77.hex_e3.Def_ChapterYangMillsGhostSector
open BookProof.YangMillsGhost














noncomputable section

open BookProof.HermiteProductCore BookProof.FarisLavine BookProof.DirectSumEsa
open BookProof.YangMillsHermite BookProof.YangMillsAbelianEsa
open BookProof.StoneBridge BookProof.EsaClosure
open BookProof.ChapterStoneResolvent

variable {K : ℕ}

set_option maxHeartbeats 1000000 in
-- the `L²` coercions of the Gauss–polynomial core make the defeq checks here expensive

theorem BookProof.YangMillsGhost.fibreHam_symmetricOn (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) (ω : Fin K → ℝ)
    (S : GConf K) : SymmetricOn (polyGaussCore (d := 99)) (fibreHam fabc ω S) := by sorry
