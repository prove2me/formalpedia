-- Prove2me | Theorems.hex_56.hex_75.Thm_GlobalTheory_T_ainf_jAdic_limit_eq_disc_sum
-- name    : GlobalTheory.T.ainf_jAdic_limit_eq_disc_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:07:02.812176+00:00
-- url     : https://prove2.me/theorems/5675368c-a627-5770-988c-b81d954a0e0d
-- title:
--   T: ainf j Adic limit eq disc sum
-- statement:
--   The T construction uses the ainf j Adic limit eq disc sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AinfJAdicLimitEqDiscSumStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AinfJAdicLimitEqDiscSumStatement.lean#L9-L10

import Mathlib
import Definitions.hex_4d.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfJAdicLimitEqDiscSum
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_a4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfJAdicLimitEqDiscSumStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.ainf_jAdic_limit_eq_disc_sum : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (ι : Type), TopBasis bk.ev bk.J ι → ∀ (w : ι → Ainf l) (z t : Ainf l), HasSum (fun i => bk.iA (w i)) (bk.iA t) → (∀ n : ℕ, ∃ F : Finset ι, ∀ G : Finset ι, F ⊆ G → z - ∑ i ∈ G, w i ∈ (bk.J ^ n).map bk.ev) → z = t := by sorry
