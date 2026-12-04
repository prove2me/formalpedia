-- Prove2me | Theorems.hex_82.hex_ea.Thm_GlobalTheory_RealIndexBound_onto_of_tied_phase
-- name    : GlobalTheory.RealIndexBound.onto_of_tied_phase
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:22:21.874576+00:00
-- url     : https://prove2.me/theorems/82eac513-5346-51f0-8ec9-89f51d40da28
-- title:
--   Real Index Bound: onto of tied phase
-- statement:
--   The Real Index Bound construction uses the onto of tied phase property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NotOntoOfCharAlone.lean#L498-L517
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NotOntoOfCharAlone.lean#L498-L517

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_ce.hex_7c.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ONLeaves
import Definitions.hex_e9.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LiftWeightComplexPointEqTwist
import Definitions.hex_ea.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThetaSeriesTies
import Definitions.hex_25.hex_16.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_ExistsCharNotOnto
import Definitions.hex_0f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassPresBasic
import Definitions.hex_3b.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NotOntoOfCharAlone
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
open NumberField IsDedekindDomain Module
open GlobalTheory GlobalTheory.RealIndexBound
open Formalism.BasicNotions Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
open GlobalTheory.OntoChain GlobalTheory.RealIndexBoundProbe
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
open Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.IndefR.FWT Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta GlobalTheory.OnTies GlobalTheory.FormTies
open scoped TensorProduct
variable {J : CoreJ D} [inst : Algebra J.Q.c.F D.what₂.LL] {R : RealDat D A J.Q.c.F} {F : Face D A}
  {κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)} {v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec}
attribute [local instance] GlobalTheory.RealIndexBound.runAlg
variable {fw : FWTie J R κ v₀} {hc : LawsCore J.toCore} {run : HeightOneSpectrum (𝓞 D.what₂.LL) → RunData J}
  {h : ∀ v, LawsP (run v).full.toTop} {hinj : Function.Injective D.what₂.OtoLL} {EX : ErrX D}
  {p : HeightOneSpectrum (𝓞 D.what₂.LL) → ℕ}
  {wL wF : HeightOneSpectrum (𝓞 D.what₂.LL) → ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)} {nT : ℕ}
  {ℓ : ∀ i : Fin D.R.m, G → (LaMod (J.Q.Dw ((i : ℕ) + 1)) J.Q.l ≃ₗ[𝓞 D.host.E] LaMod (J.Q.Dw ((i : ℕ) + 1)) J.Q.l)}
  {ph : Fin D.R.m → ℂ} {c : OnConst} {s : ℕ}

theorem GlobalTheory.RealIndexBound.onto_of_tied_phase {O : OnObj ((R.toCx F).data F.cr false) (Mir R) c} (C CH : ℝ)
    (ht : OnObjLevelCompatibility F fw hc run h hinj EX p wL wF nT ℓ ph (mirIncl R) O)
    (hOk : A.fam.Ok s) (h1 : R.grp_levels F) (h2 : R.grp_chiW) (hHV : R.models_HV) (hjV : R.models_jV) (hHW : R.models_HW)
    (hμ : R.tup_mu_conj) (hG : PhasedLift R ph) (hU : R.LUnif) (h5 : R.LTheta F) (hr : R.LRatTh F)
    (hrat : TwistedRational R F ph) (hRk : RankRows ((R.toCx F).data F.cr false))
    (hN : TieLevelNum O (rankPred D.R) D.R.f) (hSq : LeafLevelSq O (Res R) D.R.f) (hY : LeafYBound O)
    (hSup : LeafSup O) (hSp : LeafSpan O) (hS : LeafLemmaS O) (hT0 : LatticeIndexBoundAtPairs O) (hD : LeafData O) (hJ : LeafRankJ O)
    (hI : LeafIdentity O) (hT2 : LeafTW2 O) (hT1 : LeafTW1 O) (hSh : LeafShareI O) (hBS : LeafBadShare O)
    (hDG : LeafDepthGood (R.num F C CH) O) (hDR : LeafDepthRam (R.num F C CH) O) (hD2 : LeafDepth2 (R.num F C CH) O)
    (hDL : LeafDepthLevel (R.num F C CH) O) (hPg : LeafPage O) (hSz : LeafSizes O) (hX : LeafX O) (hBad : LeafBad O)
    (hJS : LeafJSum O) (hJE : LeafJExp (R.num F C CH) O) (hCE : c.CE ≤ C) (tE1 : ErrorConstantMatchesDefinition (R.num F C CH) O C) :
    (withErr R O.errOn).LOnto F C CH ∧ (TieErr O → R.LOnto F C CH) := by sorry
