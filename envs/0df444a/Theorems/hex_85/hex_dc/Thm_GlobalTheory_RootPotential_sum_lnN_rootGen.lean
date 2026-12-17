-- Prove2me | Theorems.hex_85.hex_dc.Thm_GlobalTheory_RootPotential_sum_lnN_rootGen
-- name    : GlobalTheory.RootPotential.sum_lnN_rootGen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:17:53.010619+00:00
-- url     : https://prove2.me/theorems/85dcaf06-0696-5ea2-9b54-858713640810
-- title:
--   Root Potential: sum ln N root Gen
-- statement:
--   The Root Potential construction uses the sum ln N root Gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RootGeneratorsGenerateAdapted.lean#L70-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RootGeneratorsGenerateAdapted.lean#L70-L161

import Mathlib
import Definitions.hex_78.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelGramPosSemidef
import Definitions.hex_cd.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagRootDivisorRelation
import Definitions.hex_8f.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedGramDualReverseStatement
import Definitions.hex_84.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootGeneratorsGenerateAdapted
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram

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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RootPotential
open GlobalTheory.GradedNorm GlobalTheory.HermFrame

theorem GlobalTheory.RootPotential.sum_lnN_rootGen : ∀ (D : D7) (O : Setup D) (c : O.s.Comp) (σ : D.what₂.LL →+* ℂ) (G : EigMet O.s.T.Z (embOf O.κ.e σ)) (p : Pts (O.var c) σ) (t : ∀ τ : D.host.E →+* ℂ, Fin (O.S.Dw.mult τ) → (O.var c).Fnˣ) (g : (O.Φ.C c).FrameAt p), (O.Φ.C c).Adapted p t g 1 → (∀ y, (GlobalTheory.ShFam.Pad.divOf (O.Φ.C c) (O.ex y)).GeneratesAt (under p) (rootGen O c t y)) ∧ ∀ (u : D.what₂.Tau → Fin O.N → ℝ) (lam : ∀ τ : D.what₂.Tau, Fin (O.S.Dw.mult (DV.tauEmb D τ) + O.S.Dw.mult (conjEmb (DV.tauEmb D τ))) → ℝ), (∀ τ (i : Fin (O.S.Dw.mult (DV.tauEmb D τ) + O.S.Dw.mult (conjEmb (DV.tauEmb D τ)))) (i' : Fin O.N), (i : ℕ) = i' → lam τ i = u τ i') → ∀ (e : ℕ) (HW : ∀ τ : D.what₂.Tau, (Fin e → ℂ) → Matrix (Fin (O.S.Dw.mult (DV.tauEmb D τ))) (Fin (O.S.Dw.mult (DV.tauEmb D τ))) ℂ) (Hω : ∀ τ : D.what₂.Tau, (Fin e → ℂ) → Matrix (Fin (O.S.Dw.mult (conjEmb (DV.tauEmb D τ)))) (Fin (O.S.Dw.mult (conjEmb (DV.tauEmb D τ)))) ℂ) (z : Fin e → ℂ), (∀ τ, HW τ z = (G.gram _ g (DV.tauEmb D τ))ᵀ) → (∀ τ, Hω τ z = dualRev (G.gram _ g (conjEmb (DV.tauEmb D τ)))ᵀ) → ∑ y : DV.Rt D.what₂.Tau O.N, u y.1 y.2 * lnN (C := cxSt D.what₂.LL) ((O.Φ.C c).met G (O.ex y)) (rootGen O c t y) p = -(1 / 2) * Real.log (GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram.pairWeightNormSq HW Hω id (fun _ _ => 1) (fun _ _ => 1) lam z) := by sorry
