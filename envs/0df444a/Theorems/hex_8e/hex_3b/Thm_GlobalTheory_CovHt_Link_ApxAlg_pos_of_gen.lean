-- Prove2me | Theorems.hex_8e.hex_3b.Thm_GlobalTheory_CovHt_Link_ApxAlg_pos_of_gen
-- name    : GlobalTheory.CovHt.Link.ApxAlg.pos_of_gen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T22:40:02.746552+00:00
-- url     : https://prove2.me/theorems/8e3bde9a-fb9d-5cd4-b1ab-b198a60b7c88
-- title:
--   Apx Alg: pos of gen
-- statement:
--   The Apx Alg construction uses the pos of gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InfSqNormEqExpGap.lean#L132-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InfSqNormEqExpGap.lean#L132-L137

import Mathlib
import Definitions.hex_59.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApxGap
import Definitions.hex_68.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MbarSectionsCuspidal
import Definitions.hex_26.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfSqNormEqExpGap
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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

theorem GlobalTheory.CovHt.Link.ApxAlg.pos_of_gen {F : Type} [Field F] [NumberField F] {C : CxSt F} {Y : Var F} {σ : F →+* ℂ} {Δ : Y.Dv}
    {m : C.Met Y σ Δ} {y : Pts Y σ} {f : Y.Fn} (h : PosAt m y) (hf : Δ.GeneratesAt (under y) f) :
    0 < C.pn Y σ Δ m (C.cx Y σ f) y := by sorry
