-- Prove2me | Theorems.hex_51.hex_bc.Thm_GlobalTheory_CovHt_Link_ApxAlg_pn_metsOf_pow
-- name    : GlobalTheory.CovHt.Link.ApxAlg.pn_metsOf_pow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-17T22:44:04.489209+00:00
-- url     : https://prove2.me/theorems/51bc730b-4e3e-5c96-a35d-16c60f9cdf11
-- title:
--   Apx Alg: pn mets Of pow
-- statement:
--   The Apx Alg construction uses the pn mets Of pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InfSqNormEqExpGap.lean#L145-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InfSqNormEqExpGap.lean#L145-L155

import Mathlib
import Definitions.hex_59.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApxGap
import Definitions.hex_68.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MbarSectionsCuspidal
import Definitions.hex_26.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfSqNormEqExpGap
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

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
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.CovHt.Link.ApxAlg
open AlgebraicGeometry
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ}

theorem GlobalTheory.CovHt.Link.ApxAlg.pn_metsOf_pow (x : ToroidalCompactificationData s) (Φ : s.Flag) (k : s.Comp) (σ : D.what₂.LL →+* ℂ) (e : Letter S.Dw → ℤ)
    (y : Pts (Φ.C k).Y σ) (g : (Φ.C k).Y.Fn) (hg : (divOf (Φ.C k) e).GeneratesAt (under y) g) (t : ℕ) (ht : 1 ≤ t) :
    (cxSt D.what₂.LL).pn _ σ _ (metsOf x Φ k none σ (t • e)) ((cxSt D.what₂.LL).cx _ σ (g ^ t)) y =
      (cxSt D.what₂.LL).pn _ σ _ (metsOf x Φ k none σ e) ((cxSt D.what₂.LL).cx _ σ g) y ^ t := by sorry
