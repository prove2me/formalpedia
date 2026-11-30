-- Prove2me | Theorems.hex_6f.hex_ec.Thm_GlobalTheory_UnramValue_norm_natCast_l
-- name    : GlobalTheory.UnramValue.norm_natCast_l
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T23:42:46.892414+00:00
-- url     : https://prove2.me/theorems/6fec4db2-c73e-5187-85bf-9195c11e6d47
-- title:
--   Unram Value: norm nat Cast l
-- statement:
--   The Unram Value construction uses the norm nat Cast l property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LeKurOfNorm.lean#L30-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LeKurOfNorm.lean#L30-L31

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_c5.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LeKurOfNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.UnramValue
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct IsLocalRing Polynomial
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.UnramValue.norm_natCast_l : ‖(l : Om l)‖ = (l : ℝ)⁻¹ := by sorry
