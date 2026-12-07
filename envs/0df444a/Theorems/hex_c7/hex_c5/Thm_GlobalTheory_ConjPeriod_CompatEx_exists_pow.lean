-- Prove2me | Theorems.hex_c7.hex_c5.Thm_GlobalTheory_ConjPeriod_CompatEx_exists_pow
-- name    : GlobalTheory.ConjPeriod.CompatEx.exists_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T13:03:44.219044+00:00
-- url     : https://prove2.me/theorems/c7c57a7f-4aba-5e30-9f30-fb9a423132d1
-- title:
--   Compat Ex: exists pow
-- statement:
--   The Compat Ex construction uses the exists pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompatibleEmbeddingLevel.lean#L18-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompatibleEmbeddingLevel.lean#L18-L35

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

theorem GlobalTheory.ConjPeriod.CompatEx.exists_pow (P : LocPrime l) (K : FinExt l) (t : ↥(K0 K) →ₐ[ℚ_[l]] Om l) :
    ∃ j : ℕ, ∀ c : ↥(K0 K), t c = (((⇑(P.PD K).σ)^[j] c : ↥(K0 K)) : Om l) := by sorry
