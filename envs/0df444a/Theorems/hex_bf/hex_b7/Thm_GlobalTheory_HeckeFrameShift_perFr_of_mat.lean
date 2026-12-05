-- Prove2me | Theorems.hex_bf.hex_b7.Thm_GlobalTheory_HeckeFrameShift_perFr_of_mat
-- name    : GlobalTheory.HeckeFrameShift.perFr_of_mat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T20:28:09.56268+00:00
-- url     : https://prove2.me/theorems/bfb7b7b1-3bcf-5c77-8d24-4c94d8b50e82
-- title:
--   Hecke Frame Shift: per Fr of mat
-- statement:
--   The Hecke Frame Shift construction uses the per Fr of mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HermFormEqOfImSpan.lean#L39-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HermFormEqOfImSpan.lean#L39-L70

import Mathlib
import Definitions.hex_c7.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RealPoints
import Definitions.hex_43.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseFrameOfRealizationModels
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_cf.hex_95.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_LatticeSpanMembership
import Definitions.hex_a7.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermFormEqOfImSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.L2.Pj Formalism.IndefR.Datum ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HeckeFrameShift
open NumberField ReciprocityTheory.ChartRestriction.G.FD Matrix
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.HeckeFrameShift.perFr_of_mat (X X' : Data E r) (hΨ : ∀ τ, τ ∈ X.Ψ ↔ τ ∈ X'.Ψ) (hp : X.p0 = X'.p0) (hG : X.Gm = X'.Gm)
    (N : Matrix (Fin r) (Fin r) E) (hN : IsUnit N.det) (hNu : ∀ u v, herm X.Gm (N *ᵥ u) (N *ᵥ v) = herm X.Gm u v)
    (x : Frame X.Ψ r) (x' : Frame X'.Ψ r)
    (hx : ∀ τ (h : τ ∈ X.Ψ), mat x ⟨τ, h⟩ = N.map τ * mat x' ⟨τ, (hΨ τ).1 h⟩)
    (v : Fin r → E) (τ : E →+* ℂ) (i : ℕ) :
    perFr X x (N *ᵥ v) τ i = perFr X' x' v τ i := by sorry
