-- Prove2me | Theorems.hex_97.hex_54.Thm_GlobalTheory_TraceClassRank_rankAtPlaces_of_tie
-- name    : GlobalTheory.TraceClassRank.rankAtPlaces_of_tie
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T05:46:09.234244+00:00
-- url     : https://prove2.me/theorems/9754f266-07af-53c3-adfe-a0020d72e431
-- title:
--   Trace Class Rank: rank At Places of tie
-- statement:
--   The Trace Class Rank construction uses the rank At Places of tie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TraceLatticeLeThetaLatticeAtPlace.lean#L264-L291
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TraceLatticeLeThetaLatticeAtPlace.lean#L264-L291

import Mathlib
import Definitions.hex_98.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KernelSpanOverClasses
import Definitions.hex_ea.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TraceLatticeLeThetaLatticeAtPlace
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act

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
open GlobalTheory GlobalTheory.TraceClassRank
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree
open Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT
open GlobalTheory.FormTies GlobalTheory.OnTies
open Formalism.HermitianLatticesTheory (localization₂)
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
variable {T : HeightOneSpectrum (𝓞 D.what₂.LL) → Full D} [inst : ∀ v, Algebra (T v).J.Q.c.F D.what₂.LL]
  {R : ∀ v, RealDat D A (T v).J.Q.c.F} {κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)}
  {v₀ : ∀ v (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), ((R v).MW i σ).Vec}
  {h : ∀ v, LawsP (T v).toTop} {fw : ∀ v, FWTie (T v).J (R v) κ (v₀ v)} {hinj : Function.Injective D.what₂.OtoLL} {EX : ErrX D}
  {p : HeightOneSpectrum (𝓞 D.what₂.LL) → ℕ}
  {Bs : DefBase D.what₂.LL} {Df : DefSide Bs} {S : IndefData Df} {P : Type} [Group P] [Finite P] {oc : OnConst}
  {O : OnObj S P oc} {ι : Bs.J → Fin D.R.m} {wL wF : ∀ i, WeightFamilies.Wt D ((ι i : ℕ) + 1)} {nT : ℕ}
  {z : ∀ v i, (Fin (O.nZ i) → D.what₂.LL) ≃ₗ[D.what₂.LL]
    D.what₂.LL ⊗[(recB (h v).toLawsCore).KO] (recB (h v).toLawsCore).Cusp ((ι i : ℕ) + 1) (κ (ι i))}
  {act : ∀ v i, P → (recB (h v).toLawsCore).Cusp ((ι i : ℕ) + 1) (κ (ι i)) →
    (recB (h v).toLawsCore).Cusp ((ι i : ℕ) + 1) (κ (ι i))}
  {inc : P →* G}
  {ℓ : ∀ v i, G → (LaMod ((T v).Q.Dw ((ι i : ℕ) + 1)) (T v).Q.l ≃ₗ[𝓞 D.host.E] LaMod ((T v).Q.Dw ((ι i : ℕ) + 1)) (T v).Q.l)}
  {U : Subgroup G} {ψ : U →* D.what₂.LLˣ} {ph : HeightOneSpectrum (𝓞 D.what₂.LL) → Bs.J → ℂ}
  {y : ∀ v i, (Fin (O.nX v i) → D.what₂.LL) ≃ₗ[D.what₂.LL] (Fin (srcDim A (ι i) ((R v).mu v) U ψ) → D.what₂.LL)}

theorem GlobalTheory.TraceClassRank.rankAtPlaces_of_tie
    (t : AtPair S fun v => ∀ i, OnTie (h v) (fw v) hinj EX (p v) (ι i) (wL i) (wF i) nT O v i (z v i) (act v i) inc (ℓ v i) U ψ
      (ph v i) (y v i))
    (ha : AtPair S fun v => ∀ i, ActionPin (h v) (fw v) (ι i) (ℓ v i))
    (hp : AtPair S fun v => ∀ i, RunPin (R v) (ι i) (κ (ι i)).n v (p v))
    (hi : Function.Injective inc) (hU : U ≤ inc.range)
    (hχ : AtPair S fun v => ∀ i (u : U), ((R v).FW (ι i)).chi u = 1)
    (hd : AtPair S fun v => ∀ i, FormsDetermined (R v) (ι i))
    (hK : LeafSpan O)
    (hM : AtPair S fun v => ∀ i, SpanOverClasses (R v) (ι i) U ψ (ph v i) v (p v))
    (hR : AtPair S fun v => ∀ i, ClassFullRank (R v) (ι i) U ψ (ph v i) v (p v))
    (hA : AtPair S fun v => ∀ i, CompareOffOwn (h v) (fw v) (ι i) (ℓ v i) U ψ (ph v i) v (p v))
    (hC : AtPair S fun v => ∀ i, CompareSpan (h v) (fw v) (ι i) (ℓ v i) U ψ (ph v i) v (p v)) :
    RankAtPlaces O := by sorry
