-- Prove2me | Theorems.hex_6d.hex_69.Thm_GlobalTheory_CovHt_Link_ApxAlg_gen_mbar
-- name    : GlobalTheory.CovHt.Link.ApxAlg.gen_mbar
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-17T22:41:52.016671+00:00
-- url     : https://prove2.me/theorems/6d69f996-3c6a-5e8d-ad05-d4f8f6df67c0
-- title:
--   Apx Alg: gen mbar
-- statement:
--   The Apx Alg construction uses the gen mbar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InfSqNormEqExpGap.lean#L61-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InfSqNormEqExpGap.lean#L61-L99

import Mathlib
import Definitions.hex_59.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApxGap
import Definitions.hex_68.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MbarSectionsCuspidal
import Definitions.hex_26.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfSqNormEqExpGap
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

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

theorem GlobalTheory.CovHt.Link.ApxAlg.gen_mbar (Φ : s.Flag) (L : CmList A) (x : ToroidalCompactificationData s) (P : Mean4O.PolOf x Φ) (B : ℝ) (u : AllWt.Weight S.Dw)
    (r : ℚ) (hr : 0 < r) (k : s.Comp) (σ : D.what₂.LL →+* ℂ) (y : Pts (Φ.C k).Y σ) (hy : y ∈ offBd Φ k σ) :
    (mbarOf P B (wtR L u) r k).D.GeneratesAt (under y)
      (genAt ((Φ.C k).Lw u) (under y) ^ ((mbarOf P B (wtR L u) r k).n : ℕ)) := by sorry
