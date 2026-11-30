-- Prove2me | Theorems.hex_9f.hex_bf.Thm_BookProof_NavierStokesFlow_IkebeKato_diagMax_symmetricOn
-- name    : BookProof.NavierStokesFlow.IkebeKato.diagMax_symmetricOn
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-08T23:21:30.422301+00:00
-- url     : https://prove2.me/theorems/9fbfbcd4-5fad-48fb-80db-0153534b59bd
-- title:
--   The Lean 4 theorem `diagMax_symmetricOn` in the `ChapterNavierStokesIkebeKato` chapter of the timepiece formalization
-- statement:
--   Formal statement of `BookProof.NavierStokesFlow.IkebeKato.diagMax_symmetricOn` from the timepiece Lean 4 formalization.
-- source:
--   https://github.com/leonardopedro/timepiece

-- Generated from ChapterNavierStokesIkebeKato.lean — theorem BookProof.NavierStokesFlow.IkebeKato.diagMax_symmetricOn
import Mathlib
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.IkebeKato


open scoped ENNReal



open LpNat BookProof.FarisLavine

variable {ι : Type*}

theorem BookProof.NavierStokesFlow.IkebeKato.diagMax_symmetricOn (c : ι → ℝ) : SymmetricOn (maxDom c) (diagMax c) := by sorry
