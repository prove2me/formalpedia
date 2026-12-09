-- Prove2me | Theorems.hex_88.hex_2e.Thm_GlobalTheory_MajHarnack_span_pos
-- name    : GlobalTheory.MajHarnack.span_pos
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T17:37:54.312426+00:00
-- url     : https://prove2.me/theorems/882e7a88-4ae9-58d2-8b15-47ef8f798c78
-- title:
--   Maj Harnack: span pos
-- statement:
--   The Maj Harnack construction uses the span pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MajorantHarnackHolomorphicHalfPlane.lean#L101-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MajorantHarnackHolomorphicHalfPlane.lean#L101-L104

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_fc.hex_64.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajorantConjugateTransfer
import Definitions.hex_73.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MajorantHarnackHolomorphicHalfPlane
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Complex ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Matrix
open GlobalTheory GlobalTheory.MajHarnack
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)

theorem GlobalTheory.MajHarnack.span_pos {x : Frame X.Ψ r} (hx : x ∈ X.dom) (τ : X.Ψ) {c : Fin X.p0 → ℂ} (hc : c ≠ 0) :
    0 < (hermC τ.1 X.Gm (∑ a, c a • X.colP x τ a) (∑ a, c a • X.colP x τ a)).re := by sorry
