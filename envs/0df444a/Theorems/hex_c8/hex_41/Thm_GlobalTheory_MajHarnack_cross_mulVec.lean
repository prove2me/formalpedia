-- Prove2me | Theorems.hex_c8.hex_41.Thm_GlobalTheory_MajHarnack_cross_mulVec
-- name    : GlobalTheory.MajHarnack.cross_mulVec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T17:18:42.376089+00:00
-- url     : https://prove2.me/theorems/c84149f7-fe4b-5914-aa49-dd1e7023bee7
-- title:
--   Maj Harnack: cross mul Vec
-- statement:
--   The Maj Harnack construction uses the cross mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MajorantHarnackHolomorphicHalfPlane.lean#L178-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MajorantHarnackHolomorphicHalfPlane.lean#L178-L181

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_fc.hex_64.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajorantConjugateTransfer
import Definitions.hex_73.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MajorantHarnackHolomorphicHalfPlane
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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

theorem GlobalTheory.MajHarnack.cross_mulVec (y x : Frame X.Ψ r) (τ : X.Ψ) (c : Fin X.p0 → ℂ) (b : Fin X.p0) :
    (cross X y x τ *ᵥ c) b = hermC τ.1 X.Gm (∑ a, c a • X.colP y τ a) (X.colP x τ b) := by sorry
