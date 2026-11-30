-- Prove2me | Theorems.hex_a4.hex_5c.Thm_BookProof_NavierStokesFlow_AffineFiber_affH_symmetricOn
-- name    : BookProof.NavierStokesFlow.AffineFiber.affH_symmetricOn
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-09T16:48:02.059988+00:00
-- url     : https://prove2.me/theorems/a45c03bb-2e4e-4743-951e-8c7a89bd55c4
-- title:
--   `BookProof.NavierStokesFlow.AffineFiber.affH_symmetricOn` {κ c : ℝ} (hκ : 0 ≤ κ) (hc : 0 ≤ c) : SymmetricOn (maxDom (oscSymbol (affMu κ c))) (affH hκ hc)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterNavierStokesAffineFiberEsa`.
--
--   `BookProof.NavierStokesFlow.AffineFiber.affH_symmetricOn` {κ c : ℝ} (hκ : 0 ≤ κ) (hc : 0 ≤ c) : SymmetricOn (maxDom (oscSymbol (affMu κ c))) (affH hκ hc)
--
--   Formalization note: Lean 4 identifier `BookProof.NavierStokesFlow.AffineFiber.affH_symmetricOn`.

-- Generated from ChapterNavierStokesAffineFiberEsa.lean — theorem BookProof.NavierStokesFlow.AffineFiber.affH_symmetricOn
import Mathlib
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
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

theorem BookProof.NavierStokesFlow.AffineFiber.affH_symmetricOn {κ c : ℝ} (hκ : 0 ≤ κ) (hc : 0 ≤ c) :
    SymmetricOn (maxDom (oscSymbol (affMu κ c))) (affH hκ hc) := by sorry
