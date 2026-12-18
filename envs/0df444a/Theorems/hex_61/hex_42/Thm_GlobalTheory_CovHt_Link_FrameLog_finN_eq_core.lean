-- Prove2me | Theorems.hex_61.hex_42.Thm_GlobalTheory_CovHt_Link_FrameLog_finN_eq_core
-- name    : GlobalTheory.CovHt.Link.FrameLog.finN_eq_core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T06:47:57.217257+00:00
-- url     : https://prove2.me/theorems/61422d89-591b-5900-8db1-3577f8565384
-- title:
--   Frame Log: fin N eq core
-- statement:
--   The Frame Log construction uses the fin N eq core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteNormLeExpWeightGap.lean#L197-L335
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteNormLeExpWeightGap.lean#L197-L335

import Mathlib
import Definitions.hex_37.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSymEqSingle
import Definitions.hex_cf.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteNormLeExpWeightGap
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_ea.hex_20.Thm_GlobalTheory_KeyVia_Via_comb
import Theorems.hex_72.hex_b1.Thm_GlobalTheory_RigidGeneric_Agr_comb
import Theorems.hex_72.hex_70.Thm_GlobalTheory_RigidGeneric_Pulls_comb
import Theorems.hex_30.hex_34.Thm_GlobalTheory_ZH_AbelianPart_ab
import Theorems.hex_4e.hex_c0.Thm_P2M_GlobalTheory_ShFam_Descent_Comparison__comb_d2b71234ad24
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.CovHt.Link.FrameLog
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ} (Φ : s.Flag) (k : s.Comp)
set_option maxHeartbeats 2000000

theorem GlobalTheory.CovHt.Link.FrameLog.finN_eq_core (ab : Adl (cxSt D.what₂.LL) (Φ.C k).Y) (wH wR : DV.Rt D.what₂.Tau N → (Sym D.host.E →₀ ℤ))
    (hH : ∀ x, expo S.Dw (wH x) = rootExp S x) (hR : ∀ x, expo S.Dw (wR x) = rootExp S x)
    (mH mR : Mets (Φ.C k) (cxSt D.what₂.LL)) (la : AllWt.Weight S.Dw) (τ : ℕ) (U : DV.Rt D.what₂.Tau N → ℤ)
    (hla : drSym la = ∑ x, (-((τ : ℤ) * U x)) • wR x) (d : DV.Rt D.what₂.Tau N → ℚ) {r : ℚ} (hr : 0 < r)
    (ρM ρQ : Option (DV.Rt D.what₂.Tau N) → Adl (cxSt D.what₂.LL) (Φ.C k).Y) (tM tQ : Option (DV.Rt D.what₂.Tau N) → ℚ)
    (gM gQ : ∀ σ, Pts (Φ.C k).Y σ → ℝ)
    (hρM0 : ρM none = ab) (hρMx : ∀ x, ρM (some x) = adlOf (Φ.C k) mH (wH x))
    (hρQ0 : ρQ none = ab) (hρQx : ∀ x, ρQ (some x) = adlOf (Φ.C k) mR (wR x))
    (htM0 : tM none = r) (htMx : ∀ x, tM (some x) = -(U x - r * d x))
    (htQ0 : tQ none = -1) (htQx : ∀ x, tQ (some x) = -d x)
    (hQ : (comb ρQ tQ gQ).D.Eff) (f : (Φ.C k).Y.Fn) (hf : f ∈ (comb ρM tM gM).secs τ)
    (v : HeightOneSpectrum (𝓞 D.what₂.LL)) (e : Ext v) (y : AlgPt (Φ.C k).Y) :
    finN Φ k la v e y f = (comb ρM tM gM).nrmFin v τ f e y * (comb ρQ tQ gQ).nrmFin v 1 1 e y ^ ((τ : ℝ) * r) *
      Real.exp (τ * ∑ x, (-((U x : ℝ) - r * d x)) * (lgLin (Φ.C k) (wR x) v e y - lgLin (Φ.C k) (wH x) v e y)) := by sorry
