-- Prove2me | Theorems.hex_a8.hex_88.Thm_GlobalTheory_CurvBound_IsSesq_sum_left
-- name    : GlobalTheory.CurvBound.IsSesq_sum_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:50:49.697597+00:00
-- url     : https://prove2.me/theorems/a8887569-8597-5595-8685-ae6b174b5c24
-- title:
--   Curv Bound: Is Sesq sum left
-- statement:
--   The Curv Bound construction uses the Is Sesq sum left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurvatureCompactBound.lean#L21-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurvatureCompactBound.lean#L21-L26

import Mathlib
import Definitions.hex_78.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelGramPosSemidef
import Definitions.hex_7c.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvatureCompactBound
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open CategoryTheory AlgebraicGeometry TopologicalSpace Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.R.FinalTheorems GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.CurvInterp
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CurvBound
open GlobalTheory.HermFrame ComplexConjugate
variable {V M : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup M] [Module ℂ M]

theorem GlobalTheory.CurvBound.IsSesq_sum_left {ι : Type*} {F : V → V → M} (hF : IsSesq F) (s : Finset ι) (f : ι → V)
    (y : V) : F (∑ i ∈ s, f i) y = ∑ i ∈ s, F (f i) y := by sorry
