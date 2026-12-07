-- Prove2me | Theorems.hex_8b.hex_d6.Thm_GlobalTheory_PMC_DdRLine_exists_sep
-- name    : GlobalTheory.PMC.DdRLine.exists_sep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:04:02.414486+00:00
-- url     : https://prove2.me/theorems/8bd6f511-8dd2-5aec-803a-6e0c6e8d9586
-- title:
--   Dd RLine: exists sep
-- statement:
--   The Dd RLine construction uses the exists sep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaloisEquivariantPeriodFamily.lean#L12-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaloisEquivariantPeriodFamily.lean#L12-L20

import Mathlib
import Definitions.hex_e8.hex_de.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_LtChar
import Definitions.hex_1e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjCongr
import Definitions.hex_15.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFilPIffEvPt
import Definitions.hex_40.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisEquivariantPeriodFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.PMC GlobalTheory.AinfK GlobalTheory.AcrisK GlobalTheory.BKReal GlobalTheory.ConjPeriod
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.PMC GlobalTheory.PMC.DdRLine

theorem GlobalTheory.PMC.DdRLine.exists_sep (F E : Type) [Field F] [CharZero F] [Field E] [Algebra F E] [FiniteDimensional F E] :
    ∃ e : E ⊗[F] E, (∀ a : E, (a ⊗ₜ[F] (1 : E)) * e = ((1 : E) ⊗ₜ[F] a) * e) ∧
      Algebra.TensorProduct.lmul' F e = 1 := by sorry
