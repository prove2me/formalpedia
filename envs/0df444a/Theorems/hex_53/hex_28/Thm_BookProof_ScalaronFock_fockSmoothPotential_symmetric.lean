-- Prove2me | Theorems.hex_53.hex_28.Thm_BookProof_ScalaronFock_fockSmoothPotential_symmetric
-- name    : BookProof.ScalaronFock.fockSmoothPotential_symmetric
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T11:22:45.735979+00:00
-- url     : https://prove2.me/theorems/532861bb-5b07-4752-ac8e-51c7efaa8bb4
-- title:
--   `BookProof.ScalaronFock.fockSmoothPotential_symmetric` (W : ∀ n, E n → ℝ) (hW : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (W n)) : SymmetricOn (nestedCore E) (fockSmoothPotentialOp W
-- statement:
--   Prove the following Lean 4 theorem from `ChapterScalaronFockEsa`.
--
--   `BookProof.ScalaronFock.fockSmoothPotential_symmetric` (W : ∀ n, E n → ℝ) (hW : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (W n)) : SymmetricOn (nestedCore E) (fockSmoothPotentialOp W hW)
--
--   Formalization note: Lean 4 identifier `BookProof.ScalaronFock.fockSmoothPotential_symmetric`.

-- Generated from ChapterScalaronFockEsa.lean — theorem BookProof.ScalaronFock.fockSmoothPotential_symmetric
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_c5.hex_4e.Def_ChapterStarobinskyPotential
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_de.hex_41.Def_ChapterQuantumGravityDensitized
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Mathlib
import Definitions.hex_1f.hex_4c.Def_ChapterScalaronFockEsa
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_30.hex_53.Def_ChapterScalaronCoreEsa
open BookProof.ScalaronEsa
open BookProof.ScalaronFock


open Filter Topology MeasureTheory SchwartzMap


open BookProof.FarisLavine BookProof.Starobinsky BookProof.ScalaronEsa
open BookProof.DirectSumEsa BookProof.StoneBridge BookProof.EsaClosure
open BookProof.QuantumGravityDensitized BookProof.ChapterStoneResolvent

noncomputable section

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
  [∀ n, FiniteDimensional ℝ (E n)] [∀ n, MeasurableSpace (E n)] [∀ n, BorelSpace (E n)]

theorem BookProof.ScalaronFock.fockSmoothPotential_symmetric (W : ∀ n, E n → ℝ)
    (hW : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (W n)) :
    SymmetricOn (nestedCore E) (fockSmoothPotentialOp W hW) := by sorry
