-- Prove2me | Theorems.hex_68.hex_4d.Thm_BookProof_NavierStokesFlow_AffineFiber_PairShift_pairH_symmetricOn
-- name    : BookProof.NavierStokesFlow.AffineFiber.PairShift.pairH_symmetricOn
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-09T16:47:18.288754+00:00
-- url     : https://prove2.me/theorems/684dce00-9c54-4465-bf32-8ffb81b4e022
-- title:
--   `BookProof.NavierStokesFlow.AffineFiber.PairShift.pairH_symmetricOn` : SymmetricOn (maxDom P.sym) (pairH P)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterNavierStokesAffineFiberEsa`.
--
--   `BookProof.NavierStokesFlow.AffineFiber.PairShift.pairH_symmetricOn` : SymmetricOn (maxDom P.sym) (pairH P)
--
--   Formalization note: Lean 4 identifier `BookProof.NavierStokesFlow.AffineFiber.PairShift.pairH_symmetricOn`.

-- Generated from ChapterNavierStokesAffineFiberEsa.lean — theorem BookProof.NavierStokesFlow.AffineFiber.PairShift.pairH_symmetricOn
import Mathlib
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Definitions.hex_18.hex_3f.Def_ChapterNavierStokesShiftHamiltonian
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.ShiftHamiltonian.ShiftData
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.AffineFiber


open scoped ENNReal



open LpNat BookProof.FarisLavine IkebeKato HermiteFarisLavine ShiftHamiltonian

variable {ι : Type*}

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] {D : Submodule ℂ F}
variable (P : PairShift ι)

theorem BookProof.NavierStokesFlow.AffineFiber.PairShift.pairH_symmetricOn : SymmetricOn (maxDom P.sym) (pairH P) := by sorry
