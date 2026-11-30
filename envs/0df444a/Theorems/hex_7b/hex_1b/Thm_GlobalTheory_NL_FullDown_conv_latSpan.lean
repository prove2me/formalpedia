-- Prove2me | Theorems.hex_7b.hex_1b.Thm_GlobalTheory_NL_FullDown_conv_latSpan
-- name    : GlobalTheory.NL.FullDown.conv_latSpan
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:00:43.729981+00:00
-- url     : https://prove2.me/theorems/7b1b8f14-bcf6-56e6-8f4f-ae42be4ebad1
-- title:
--   Full Down: conv lat Span
-- statement:
--   The Full Down construction uses the conv lat Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachExpansionLatticeFullDescends.lean#L129-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachExpansionLatticeFullDescends.lean#L129-L140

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

theorem GlobalTheory.NL.FullDown.conv_latSpan {ι : Type} (ex : ι → ℤ → M) (hs : ∀ x, Bd (ex x)) (q : PowerSeries L)
    (Λ : Submodule L (ℤ → M)) (hx : ∀ (e : PowerSeries L) x, conv e (conv q (ex x)) ∈ Λ) (f : ℤ → M)
    (hf : f ∈ latSpan (LL := L) ex) : Bd f ∧ conv q f ∈ Λ := by sorry
