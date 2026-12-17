-- Prove2me | Theorems.hex_6d.hex_0d.Thm_GlobalTheory_BadPt_TwoLagr_span_eq_top
-- name    : GlobalTheory.BadPt.TwoLagr.span_eq_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:34:22.992+00:00
-- url     : https://prove2.me/theorems/6d0d19d4-689a-535c-8688-cc60aebd0ca4
-- title:
--   Two Lagr: span eq top
-- statement:
--   The Two Lagr construction uses the span eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedLatticeLagrangianSymplectic.lean#L44-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedLatticeLagrangianSymplectic.lean#L44-L83

import Mathlib
import Definitions.hex_b4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLatticesComplete
import Definitions.hex_6a.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedLatticeLagrangianSymplectic
import Theorems.hex_9d.hex_b4.Thm_GlobalTheory_CoordSep_IsThetaFam_span_eq_top
import Theorems.hex_0c.hex_ee.Thm_GlobalTheory_DualFamily_span_eq_top
import Theorems.hex_c0.hex_87.Thm_GlobalTheory_EmbSpan_span_eq_top
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_1f.hex_e4.Thm_GlobalTheory_RepUniq_span_eq_top
import Theorems.hex_8f.hex_52.Thm_GlobalTheory_ThetaCoord_span_eq_top
import Theorems.hex_d6.hex_25.Thm_GlobalTheory_ZH_WtGen_span_eq_top
import Theorems.hex_b0.hex_7d.Thm_GlobalTheory_ZV_FormSec_span_eq_top

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.BadPt
open GlobalTheory.BadPt.TwoLagr
open Module
variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {K : Type} [Field K] [Algebra R K]
  [IsFractionRing R K] {H : Type*} [AddCommGroup H] [Module K H] [Module R H] [IsScalarTower R K H]
  [Module.Finite K H] {β : LinearMap.BilinForm K H}

theorem GlobalTheory.BadPt.TwoLagr.span_eq_top (hβ : Function.Injective β) {F : Submodule K H} (hF : IsLagr β F)
    {Λ : Submodule R H} (hΛ : Λ.FG) (h : IsAdapted β F (Λ ⊓ F.restrictScalars R) Λ) :
    Submodule.span K (Λ : Set H) = ⊤ := by sorry
