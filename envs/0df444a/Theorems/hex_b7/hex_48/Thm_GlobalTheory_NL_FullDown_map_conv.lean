-- Prove2me | Theorems.hex_b7.hex_48.Thm_GlobalTheory_NL_FullDown_map_conv
-- name    : GlobalTheory.NL.FullDown.map_conv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:55:31.246482+00:00
-- url     : https://prove2.me/theorems/b7483429-bdab-5d6c-9e9b-cb277aa26e9a
-- title:
--   Full Down: map conv
-- statement:
--   The Full Down construction uses the map conv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachExpansionLatticeFullDescends.lean#L166-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachExpansionLatticeFullDescends.lean#L166-L173

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_62.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionLatticeFullDescends
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.FullDown
variable {L M : Type} [Field L] [AddCommGroup M] [Module L M]

theorem GlobalTheory.NL.FullDown.map_conv {ι : Type} (ex : ι → ℤ → M) (hs : ∀ x, Bd (ex x)) {p : L} (hp : p ≠ 0)
    (φ : M →ₗ[L] M) (e : PowerSeries L) (f : ℤ → M)
    (hf : f ∈ (latSpan (LL := L) ex).map (Tw p φ)) : conv e f ∈ (latSpan (LL := L) ex).map (Tw p φ) := by sorry
