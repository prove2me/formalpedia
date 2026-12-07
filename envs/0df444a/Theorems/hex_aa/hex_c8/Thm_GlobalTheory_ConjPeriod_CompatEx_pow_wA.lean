-- Prove2me | Theorems.hex_aa.hex_c8.Thm_GlobalTheory_ConjPeriod_CompatEx_pow_wA
-- name    : GlobalTheory.ConjPeriod.CompatEx.pow_wA
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:03:47.760647+00:00
-- url     : https://prove2.me/theorems/aac8c64d-9859-5e70-8c8e-a6ff2f76e23c
-- title:
--   Compat Ex: pow w A
-- statement:
--   The Compat Ex construction uses the pow w A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompatibleEmbeddingLevel.lean#L37-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompatibleEmbeddingLevel.lean#L37-L42

import Mathlib
import Definitions.hex_e8.hex_de.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_LtChar
import Definitions.hex_1e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjCongr
import Definitions.hex_15.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFilPIffEvPt
import Definitions.hex_82.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IterateFinrank
import Definitions.hex_ae.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusOrderOnMaxUnramified
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_51.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompatibleEmbeddingLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.PMC GlobalTheory.AinfK GlobalTheory.AcrisK GlobalTheory.BKReal GlobalTheory.ConjPeriod
open scoped Formalism.Per
open GlobalTheory GlobalTheory.ConjPeriod GlobalTheory.ConjPeriod.CompatEx
variable {l : ℕ} [hl : Fact l.Prime]

theorem GlobalTheory.ConjPeriod.CompatEx.pow_wA (a : ℕ) [NeZero a] (j : ℕ) (w : Wq l a) :
    (Per.φA l ^ j) (wA l a w) = wA l a ((sigma l a ^ j) w) := by sorry
