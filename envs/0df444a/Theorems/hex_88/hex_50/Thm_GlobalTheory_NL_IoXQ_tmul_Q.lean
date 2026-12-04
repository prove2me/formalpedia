-- Prove2me | Theorems.hex_88.hex_50.Thm_GlobalTheory_NL_IoXQ_tmul_Q
-- name    : GlobalTheory.NL.IoXQ.tmul_Q
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T04:19:32.334481+00:00
-- url     : https://prove2.me/theorems/8850e848-6c42-5035-aeae-ebbdd8526393
-- title:
--   Io XQ: tmul Q
-- statement:
--   The Io XQ construction uses the tmul Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachInclusionXQFrobenius.lean#L112-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachInclusionXQFrobenius.lean#L112-L117

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionInjectiveSaturatedInter
import Definitions.hex_33.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionXQFrobenius
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.IoXQ
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL PowerSeries

theorem GlobalTheory.NL.IoXQ.tmul_Q {Z O A : Type} [CommRing Z] [CommRing O] [CommRing A] [Algebra Z O] [Algebra Z A]
    (t u : A) (m p : ℕ) (h : t ^ m = u) :
    ∑ i ∈ Finset.range p, ((1 + (1 : O) ⊗ₜ[Z] (t - 1)) ^ m) ^ i = (1 : O) ⊗ₜ[Z] (∑ i ∈ Finset.range p, u ^ i) := by sorry
