-- Prove2me | Theorems.hex_95.hex_4f.Thm_GlobalTheory_FlagFibre_FundPre_ae_lact_notMem
-- name    : GlobalTheory.FlagFibre.FundPre.ae_lact_notMem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T01:07:39.087191+00:00
-- url     : https://prove2.me/theorems/954f4bbf-76d5-584e-9a06-62889f2b8cd2
-- title:
--   Fund Pre: ae lact not Mem
-- statement:
--   The Fund Pre construction uses the ae lact not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsFundamentalSetChartPreimageFundamentalDomain.lean#L11-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsFundamentalSetChartPreimageFundamentalDomain.lean#L11-L33

import Mathlib
import Definitions.hex_c4.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBlockOrderedSumEquivTrueIndex
import Definitions.hex_58.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFundamentalSetChartPreimageFundamentalDomain
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField MeasureTheory Formalism.DegreeFormula Formalism.MJ Formalism.UG Formalism.L2.Geo
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates GlobalTheory.HodgeDomain GlobalTheory.TrueCx GlobalTheory.FlagFibre
open scoped ComplexOrder ENNReal
open GlobalTheory GlobalTheory.FlagFibre GlobalTheory.FlagFibre.FundPre
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.FlagFibre.FundPre.ae_lact_notMem (X : Data E r) {x0 : Frame X.Ψ r} (ho : IsOrth X x0)
    {Bad : Set (Frame X.Ψ r)} (hB : MeasurableSet Bad)
    (hinv : ∀ x, ∀ b ∈ Bor X.Ψ r, (rmul x b ∈ Bad ↔ x ∈ Bad))
    (h0 : ∀ᵐ z ∂muF X x0, cpt X x0 z ∉ Bad) {γ : GL (Fin r) E} (hγ : γ ∈ X.Γ) :
    ∀ᵐ z ∂muF X x0, lact γ (cpt X x0 z) ∉ Bad := by sorry
