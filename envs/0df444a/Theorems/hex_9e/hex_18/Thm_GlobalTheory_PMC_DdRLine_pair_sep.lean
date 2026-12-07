-- Prove2me | Theorems.hex_9e.hex_18.Thm_GlobalTheory_PMC_DdRLine_pair_sep
-- name    : GlobalTheory.PMC.DdRLine.pair_sep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:03:56.491322+00:00
-- url     : https://prove2.me/theorems/9e183819-8fe7-57fc-ba3d-89abb166e14a
-- title:
--   Dd RLine: pair sep
-- statement:
--   The Dd RLine construction uses the pair sep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaloisEquivariantPeriodFamily.lean#L24-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaloisEquivariantPeriodFamily.lean#L24-L40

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
open Classical

theorem GlobalTheory.PMC.DdRLine.pair_sep {F E Ω : Type} [Field F] [Field E] [Field Ω] [Algebra F E] [Algebra F Ω]
    (e : E ⊗[F] E) (h1 : ∀ a : E, (a ⊗ₜ[F] (1 : E)) * e = ((1 : E) ⊗ₜ[F] a) * e)
    (h2 : Algebra.TensorProduct.lmul' F e = 1) (ν ν' : E →ₐ[F] Ω) :
    Algebra.TensorProduct.productMap ν ν' e = if ν = ν' then 1 else 0 := by sorry
