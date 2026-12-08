-- Prove2me | Theorems.hex_c2.hex_5b.Thm_GlobalTheory_TrueCx_TorHolo_domTor_holo_immersion
-- name    : GlobalTheory.TrueCx.TorHolo.domTor_holo_immersion
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T01:46:52.92076+00:00
-- url     : https://prove2.me/theorems/c25b6828-4594-5d57-b57f-3ee9e2d000f8
-- title:
--   Tor Holo: dom Tor holo immersion
-- statement:
--   The Tor Holo construction uses the dom Tor holo immersion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsHolToOfOpenImmersion.lean#L238-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsHolToOfOpenImmersion.lean#L238-L264

import Mathlib
import Definitions.hex_cf.hex_91.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LinearIndependentVecC
import Definitions.hex_c1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFramesOfHolPeriods
import Definitions.hex_f7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenAndFderivMoebI
import Definitions.hex_e7.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLinearEquivLift
import Definitions.hex_66.hex_1f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_HolPair
import Definitions.hex_13.hex_17.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_ConjugateConjugate
import Definitions.hex_c5.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHolToOfOpenImmersion
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_AbLaw_SecOnR_flat
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_AbLaw_SecOn_flat
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_3a.hex_45.Thm_GlobalTheory_Retract_flat
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_cf.hex_87.Thm_GlobalTheory_Serre_IsTensor_flat
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix
open Formalism.DegreeFormula Formalism.MJ Formalism.UG Formalism.L2.Geo Formalism.L2.PjFree
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.PullbackSections
open GlobalTheory GlobalTheory.HodgeDomain GlobalTheory.LieMet GlobalTheory.CxPts GlobalTheory.TrueCx
open GlobalTheory.AllWt (Psi)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TrueCx GlobalTheory.TrueCx.TorHolo

theorem GlobalTheory.TrueCx.TorHolo.domTor_holo_immersion : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (Y : Model Xo c (RingHom.id c.F)) (σ : c.F →+* ℂ) (r j : ℕ) (U : Unf Xo c σ r) (hU : IsUnf U) (e : Dw.p = j) (hσ : GoodEmb c σ) (Tau : Type) [Fintype Tau] (T : Tau ≃ Psi H) (k : U.Comp), ContinuousOn (domTor Y U hU e T k) (DomI Tau j (r - j)) ∧ ∀ (ch : AlgChart (torStr Y σ) (RingHom.id ℂ) Dw.dim) (z : Pt Tau j (r - j)), z ∈ DomI Tau j (r - j) → domTor Y U hU e T k z ∈ ch.e.source → DifferentiableAt ℂ (fun v => ch.e (domTor Y U hU e T k (unflat v))) (flat z) ∧ Function.Injective (fderiv ℂ (fun v => ch.e (domTor Y U hU e T k (unflat v))) (flat z)) := by sorry
