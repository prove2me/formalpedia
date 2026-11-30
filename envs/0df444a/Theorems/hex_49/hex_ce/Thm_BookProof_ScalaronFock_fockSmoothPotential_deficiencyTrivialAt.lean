-- Prove2me | Theorems.hex_49.hex_ce.Thm_BookProof_ScalaronFock_fockSmoothPotential_deficiencyTrivialAt
-- name    : BookProof.ScalaronFock.fockSmoothPotential_deficiencyTrivialAt
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T11:22:51.319981+00:00
-- url     : https://prove2.me/theorems/49ced272-2e6d-40f3-9582-bd0db0661622
-- title:
--   `BookProof.ScalaronFock.fockSmoothPotential_deficiencyTrivialAt` (W : ∀ n, E n → ℝ) (hW : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (W n)) {z : ℂ} (hz : z.im ≠ 0) :...
-- statement:
--   Prove the following Lean 4 theorem from `ChapterScalaronFockEsa`.
--
--   `BookProof.ScalaronFock.fockSmoothPotential_deficiencyTrivialAt` (W : ∀ n, E n → ℝ) (hW : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (W n)) {z : ℂ} (hz : z.im ≠ 0) : DeficiencyTrivialAt (nestedCore E) (fockSmoothPotentialOp W hW) z
--
--   Formalization note: Lean 4 identifier `BookProof.ScalaronFock.fockSmoothPotential_deficiencyTrivialAt`.

-- Generated from ChapterScalaronFockEsa.lean — theorem BookProof.ScalaronFock.fockSmoothPotential_deficiencyTrivialAt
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

theorem BookProof.ScalaronFock.fockSmoothPotential_deficiencyTrivialAt (W : ∀ n, E n → ℝ)
    (hW : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (W n)) {z : ℂ} (hz : z.im ≠ 0) :
    DeficiencyTrivialAt (nestedCore E) (fockSmoothPotentialOp W hW) z := by sorry
