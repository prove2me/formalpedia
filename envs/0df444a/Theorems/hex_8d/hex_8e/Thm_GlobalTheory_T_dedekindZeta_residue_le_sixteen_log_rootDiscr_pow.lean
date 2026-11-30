-- Prove2me | Theorems.hex_8d.hex_8e.Thm_GlobalTheory_T_dedekindZeta_residue_le_sixteen_log_rootDiscr_pow
-- name    : GlobalTheory.T.dedekindZeta_residue_le_sixteen_log_rootDiscr_pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:49:38.607539+00:00
-- url     : https://prove2.me/theorems/8d8ecd2b-9be2-416b-8e9c-e20a399b9d48
-- title:
--   T: dedekind Zeta residue le sixteen log root Discr pow
-- statement:
--   The T construction uses the dedekind Zeta residue le sixteen log root Discr pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DedekindZetaResidueLeSixteenLogRootDiscrPowStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DedekindZetaResidueLeSixteenLogRootDiscrPowStatement.lean#L6-L7

import Mathlib
import Definitions.hex_c5.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DedekindZetaResidueLeSixteenLogRootDiscrPow
import Definitions.hex_49.hex_4e.Def_Formalism_HermitianLattices_StatementMass
import Definitions.hex_26.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DedekindZetaResidueLeSixteenLogRootDiscrPowStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Finset
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.dedekindZeta_residue_le_sixteen_log_rootDiscr_pow : ∀ (K : Type) [Field K] [NumberField K], IsTotallyComplex K → 0 < dedekindZeta_residue K ∧ dedekindZeta_residue K ≤ (16 * Real.log (2 * Formalism.HermitianLatticesTheory.vInv K)) ^ (2 * Formalism.HermitianLatticesTheory.fDeg K) := by sorry
