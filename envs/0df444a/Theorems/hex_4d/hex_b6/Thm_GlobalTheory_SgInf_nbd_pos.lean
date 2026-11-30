-- Prove2me | Theorems.hex_4d.hex_b6.Thm_GlobalTheory_SgInf_nbd_pos
-- name    : GlobalTheory.SgInf.nbd_pos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:49:49.734959+00:00
-- url     : https://prove2.me/theorems/4db65056-54d6-5688-81b2-dabd63eff28c
-- title:
--   Sg Inf: nbd pos
-- statement:
--   The Sg Inf construction uses the nbd pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HaarCompactLtTop.lean#L56-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HaarCompactLtTop.lean#L56-L67

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_17.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClosedSubgroupBesselHaarFiniteCompactPosOpenStatement
import Definitions.hex_32.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupsClosedUnitaryWCompactStatement
import Definitions.hex_22.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarCompactLtTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.SgInf
variable {k r : ℕ}

theorem GlobalTheory.SgInf.nbd_pos {μ : Measure (Mt k r)} (hμ : IsHaarOn (GG k r) μ) (j : ℕ) : 0 < μ (nbd k r j) := by sorry
