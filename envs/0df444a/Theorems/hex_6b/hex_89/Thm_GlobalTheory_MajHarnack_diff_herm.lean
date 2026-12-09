-- Prove2me | Theorems.hex_6b.hex_89.Thm_GlobalTheory_MajHarnack_diff_herm
-- name    : GlobalTheory.MajHarnack.diff_herm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T17:44:47.778188+00:00
-- url     : https://prove2.me/theorems/6b893082-5e20-5e78-ac7b-b8ae250f99ec
-- title:
--   Maj Harnack: diff herm
-- statement:
--   The Maj Harnack construction uses the diff herm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MajorantHarnackHolomorphicHalfPlane.lean#L200-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MajorantHarnackHolomorphicHalfPlane.lean#L200-L206

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_fc.hex_64.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajorantConjugateTransfer
import Definitions.hex_73.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MajorantHarnackHolomorphicHalfPlane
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

theorem GlobalTheory.MajHarnack.diff_herm {s : Set ℂ} {x : ℂ → Frame X.Ψ r} (hx : DifferentiableOn ℂ x s) (τ : X.Ψ)
    (a : Fin X.p0) (v : Fin r → ℂ) :
    DifferentiableOn ℂ (fun z => hermC τ.1 X.Gm (X.colP (x z) τ a) v) s := by sorry
