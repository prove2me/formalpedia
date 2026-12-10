-- Prove2me | Theorems.hex_5b.hex_fb.Thm_GlobalTheory_TraceLattice_trace_gen_mem
-- name    : GlobalTheory.TraceLattice.trace_gen_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T05:44:40.771501+00:00
-- url     : https://prove2.me/theorems/5bfbaebe-32ad-50bb-a324-e3659b70bb7b
-- title:
--   Trace Lattice: trace gen mem
-- statement:
--   The Trace Lattice construction uses the trace gen mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LeafDataOfOnTieOfIntegral.lean#L152-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LeafDataOfOnTieOfIntegral.lean#L152-L165

import Mathlib
import Definitions.hex_ea.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThetaSeriesTies
import Definitions.hex_29.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TwistTrivialOnRational
import Definitions.hex_25.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDetOfMemSt
import Definitions.hex_3a.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightOnDatum
import Definitions.hex_5e.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAlgebraMapOfSigRFixed
import Definitions.hex_fc.hex_be.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_OrientationExclusive
import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_d2.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LeafDataOfOnTieOfIntegral
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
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
variable {T : Full D} {h : LawsP T.toTop} {j : ℕ} {w : WeightFamilies.Wt D j} {K : Type} [Field K] [NumberField K]
  [Algebra (recB h.toLawsCore).KO K] {n : ℕ}
  {z : (Fin n → K) ≃ₗ[K] K ⊗[(recB h.toLawsCore).KO] (recB h.toLawsCore).Cusp j w} {P : Type} [Group P]
  {ρ : Representation K P (Fin n → K)} {U : Subgroup P} [Fintype U] {ψ : P → 𝓞 K}
  {ℓ : P → (LaMod (T.Q.Dw j) T.Q.l ≃ₗ[𝓞 D.host.E] LaMod (T.Q.Dw j) T.Q.l)}
  {act : P → (recB h.toLawsCore).Cusp j w → (recB h.toLawsCore).Cusp j w}

theorem GlobalTheory.TraceLattice.trace_gen_mem (hT : LawsFull T) (hj : InR D j) (hxi : TwistTrivialOnRational T j) (hn : w.n = D.R.nV)
    (hρ : ∀ g F, ρ g (z.symm (1 ⊗ₜ F)) = z.symm (1 ⊗ₜ act g F)) (hact : IsLevAct T.toTop h j w ℓ act)
    (hdet : ∀ u ∈ U, DetOne (ℓ u)) (hc : ∀ f ∈ T.toTop.sh j w, f ∈ cutR T.C j w)
    (F : (recB h.toLawsCore).Cusp j w) (hF : (F.1 : T.R j) ∈ T.toTop.sh j w) :
    trace ρ U ψ (z.symm (1 ⊗ₜ F)) ∈ thetaEig h j w z U ψ ℓ := by sorry
