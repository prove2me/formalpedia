-- Prove2me | Theorems.hex_65.hex_c6.Thm_GlobalTheory_LeadingMinors_killCompl_det_X
-- name    : GlobalTheory.LeadingMinors.killCompl_det_X
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T00:52:03.978854+00:00
-- url     : https://prove2.me/theorems/65c6cdf1-fb30-4f73-bf10-0774de62d161
-- title:
--   Leading Minors: kill Compl det X
-- statement:
--   The Leading Minors construction uses the kill Compl det X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CoeffProdLeadingMinors.lean#L38-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CoeffProdLeadingMinors.lean#L38-L55

import Mathlib
import Definitions.hex_02.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChg
import Definitions.hex_ef.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CoeffProdLeadingMinors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB
open GlobalTheory GlobalTheory.LeadingMinors
open MvPowerSeries

theorem GlobalTheory.LeadingMinors.killCompl_det_X {k σ ρ ι : Type*} [CommRing k] [Fintype ι]
    [DecidableEq ι] {f : ρ → σ} (hf : Function.Injective f) (v : ι → ι → σ) (u : ι → ρ)
    (hd : ∀ a, v a a = f (u a)) (ho : ∀ a i, a ≠ i → v a i ∉ Set.range f) :
    MvPolynomial.killCompl hf
      (Matrix.of fun a i : ι => (MvPolynomial.X (v a i) : MvPolynomial σ k)).det =
      MvPolynomial.monomial (∑ a, Finsupp.single (u a) 1) 1 := by sorry
