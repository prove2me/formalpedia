-- Prove2me | Theorems.hex_59.hex_f2.Thm_GlobalTheory_CuspFrom_FlowMaj_maj_nonneg
-- name    : GlobalTheory.CuspFrom.FlowMaj.maj_nonneg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T17:38:49.569883+00:00
-- url     : https://prove2.me/theorems/59f2056c-3106-5d05-8a34-c499c5d19831
-- title:
--   Flow Maj: maj nonneg
-- statement:
--   The Flow Maj construction uses the maj nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsotropicFlowMajorantCauchySchwarz.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsotropicFlowMajorantCauchySchwarz.lean#L25-L28

import Mathlib
import Definitions.hex_b1.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrbitThickSt
import Definitions.hex_5e.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajPos
import Definitions.hex_67.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsotropicFlowMajorantCauchySchwarz
import Theorems.hex_4a.hex_9d.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantConjugateTransfer_maj_nonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Complex ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.CuspFrom
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.CuspFrom GlobalTheory.CuspFrom.FlowMaj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)

theorem GlobalTheory.CuspFrom.FlowMaj.maj_nonneg {x : Frame X.Ψ r} (hx : x ∈ X.dom) (τ : X.Ψ) (v : Fin r → ℂ) : 0 ≤ X.maj x τ v := by sorry
