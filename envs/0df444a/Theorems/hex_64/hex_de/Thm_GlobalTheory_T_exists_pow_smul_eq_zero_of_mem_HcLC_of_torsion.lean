-- Prove2me | Theorems.hex_64.hex_de.Thm_GlobalTheory_T_exists_pow_smul_eq_zero_of_mem_HcLC_of_torsion
-- name    : GlobalTheory.T.exists_pow_smul_eq_zero_of_mem_HcLC_of_torsion
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:40:28.451882+00:00
-- url     : https://prove2.me/theorems/64dee879-8bf8-5d1d-b37c-eac458a309a7
-- title:
--   T: exists pow smul eq zero of mem Hc LC of torsion
-- statement:
--   The T construction uses the exists pow smul eq zero of mem Hc LC of torsion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HcLCExistsPowSmulEqZeroStatement.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HcLCExistsPowSmulEqZeroStatement.lean#L12-L15

import Mathlib
import Definitions.hex_84.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HcLCExistsPowSmulEqZero
import Mathlib
import Definitions.hex_a9.hex_69.Def_Formalism_CharacterColumnKernels_StatementRho
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_03.hex_df.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_Statement
import Definitions.hex_54.hex_2b.Def_ReciprocityTheory_Hypotheses_GalCohDefs
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_b0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevRepZApply
import Definitions.hex_ed.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HcLCExistsPowSmulEqZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_pow_smul_eq_zero_of_mem_HcLC_of_torsion : ∀ {O : Type} [CommRing O] {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
    {M : Type} [AddCommGroup M] [Module O M] (ρ : Representation O G M) (ϖ : O),
    (∀ m : M, ∃ n : ℕ, ϖ ^ n • m = 0) → ∀ x ∈ ReciprocityTheory.ChartRestriction.T2.HcLC ρ, ∃ n : ℕ, ϖ ^ n • x = 0 := by sorry
