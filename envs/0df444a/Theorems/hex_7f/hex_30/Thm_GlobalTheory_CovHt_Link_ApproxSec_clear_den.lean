-- Prove2me | Theorems.hex_7f.hex_30.Thm_GlobalTheory_CovHt_Link_ApproxSec_clear_den
-- name    : GlobalTheory.CovHt.Link.ApproxSec.clear_den
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:20:14.171547+00:00
-- url     : https://prove2.me/theorems/7f309199-3ff0-533a-8e31-7c1f84fbf0fe
-- title:
--   Approx Sec: clear den
-- statement:
--   The Approx Sec construction uses the clear den property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MbarSectionsCuspidal.lean#L60-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MbarSectionsCuspidal.lean#L60-L78

import Mathlib
import Definitions.hex_76.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeVolSlopeOfTendsto
import Definitions.hex_68.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MbarSectionsCuspidal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology AlgebraicGeometry
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal TensorProduct
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.CovHt.Link.ApproxSec

theorem GlobalTheory.CovHt.Link.ApproxSec.clear_den {F : Type} [Field F] {Y : Var F} {Δ B Λ : Y.Dv} {n : ℕ} (hn : 0 < n) {r : ℚ} (hr : 0 < r)
    (e : ((n : ℚ)⁻¹ ⊗ₜ[ℤ] Δ : ℚ ⊗[ℤ] Y.Dv) = 1 ⊗ₜ Λ - r ⊗ₜ B) :
    ∃ a m : ℕ, 0 < a ∧ 0 < m ∧ a • Δ + m • B = (n * a) • Λ := by sorry
