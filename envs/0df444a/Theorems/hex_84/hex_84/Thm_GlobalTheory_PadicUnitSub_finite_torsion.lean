-- Prove2me | Theorems.hex_84.hex_84.Thm_GlobalTheory_PadicUnitSub_finite_torsion
-- name    : GlobalTheory.PadicUnitSub.finite_torsion
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:32:54.175541+00:00
-- url     : https://prove2.me/theorems/84847a36-9d72-567b-904f-615f46dad96c
-- title:
--   Padic Unit Sub: finite torsion
-- statement:
--   The Padic Unit Sub construction uses the finite torsion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsGamGamKTorsion.lean#L60-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsGamGamKTorsion.lean#L60-L70

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_79.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormPowSubOneOfNotDvd
import Definitions.hex_5c.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGamGamKTorsion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
open GlobalTheory GlobalTheory.PadicUnitSub
variable {l : ℕ} [hl : Fact l.Prime]

theorem GlobalTheory.PadicUnitSub.finite_torsion : {u : ℤ_[l]ˣ | IsOfFinOrder u}.Finite := by sorry
