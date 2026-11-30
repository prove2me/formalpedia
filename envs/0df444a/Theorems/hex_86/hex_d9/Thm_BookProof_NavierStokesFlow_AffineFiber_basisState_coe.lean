-- Prove2me | Theorems.hex_86.hex_d9.Thm_BookProof_NavierStokesFlow_AffineFiber_basisState_coe
-- name    : BookProof.NavierStokesFlow.AffineFiber.basisState_coe
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-09T16:49:08.470869+00:00
-- url     : https://prove2.me/theorems/86d94b17-2562-454b-9f1e-b98630861347
-- title:
--   `BookProof.NavierStokesFlow.AffineFiber.basisState_coe` (κ c : ℝ) (n m : ℕ) : ((basisState κ c n : L2I ℕ) : ℕ → ℂ) m = if m = n then 1 else 0
-- statement:
--   Prove the following Lean 4 theorem from `ChapterNavierStokesAffineFiberEsa`.
--
--   `BookProof.NavierStokesFlow.AffineFiber.basisState_coe` (κ c : ℝ) (n m : ℕ) : ((basisState κ c n : L2I ℕ) : ℕ → ℂ) m = if m = n then 1 else 0
--
--   Formalization note: Lean 4 identifier `BookProof.NavierStokesFlow.AffineFiber.basisState_coe`.

-- Generated from ChapterNavierStokesAffineFiberEsa.lean — theorem BookProof.NavierStokesFlow.AffineFiber.basisState_coe
import Mathlib
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_47.hex_a2.Def_ChapterNavierStokesHermiteFarisLavine
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.AffineFiber


open scoped ENNReal



open LpNat BookProof.FarisLavine IkebeKato HermiteFarisLavine ShiftHamiltonian

variable {ι : Type*}

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] {D : Submodule ℂ F}
variable (P : PairShift ι)

theorem BookProof.NavierStokesFlow.AffineFiber.basisState_coe (κ c : ℝ) (n m : ℕ) :
    ((basisState κ c n : L2I ℕ) : ℕ → ℂ) m = if m = n then 1 else 0 := by sorry
