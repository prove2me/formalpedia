-- Prove2me | Theorems.hex_6d.hex_71.Thm_GlobalTheory_TraceLattice_sum_eq_trace_cusp
-- name    : GlobalTheory.TraceLattice.sum_eq_trace_cusp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:22:52.323367+00:00
-- url     : https://prove2.me/theorems/6d712474-6936-5f65-af40-8476d80305f0
-- title:
--   Trace Lattice: sum eq trace cusp
-- statement:
--   The Trace Lattice construction uses the sum eq trace cusp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LeafDataOfOnTieOfIntegral.lean#L110-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LeafDataOfOnTieOfIntegral.lean#L110-L115

import Mathlib
import Definitions.hex_ea.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThetaSeriesTies
import Definitions.hex_29.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TwistTrivialOnRational
import Definitions.hex_25.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDetOfMemSt
import Definitions.hex_3a.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightOnDatum
import Definitions.hex_5e.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAlgebraMapOfSigRFixed
import Definitions.hex_fc.hex_be.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_OrientationExclusive
import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_d2.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LeafDataOfOnTieOfIntegral
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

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
open GlobalTheory GlobalTheory.TraceLattice
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.EigenvalueLevelCeiling
open Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT
open GlobalTheory.FormTies GlobalTheory.OnTies
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {F K : Type} [Field F] [Field K] [NumberField K] [Algebra F K] {n : ℕ}

theorem GlobalTheory.TraceLattice.sum_eq_trace_cusp {B : WeightFamilies.Prov D} {j : ℕ} {w : WeightFamilies.Wt D j} [Algebra B.KO K]
    {z : (Fin n → K) ≃ₗ[K] K ⊗[B.KO] B.Cusp j w} {P : Type} [Group P]
    {ρ : Representation K P (Fin n → K)} {U : Subgroup P} [Fintype U] (ψ : P → 𝓞 K) {act : P → B.Cusp j w → B.Cusp j w}
    (hρ : ∀ g y, ρ g (z.symm (1 ⊗ₜ y)) = z.symm (1 ⊗ₜ act g y)) {f : U → B.Cusp j w} {y : B.Cusp j w}
    (hf : ∀ u : U, act u (f u) = y) :
    ∑ᶠ u : U, ψ (u : P) • z.symm (1 ⊗ₜ[B.KO] f u) = trace ρ U ψ (z.symm (1 ⊗ₜ y)) := by sorry
