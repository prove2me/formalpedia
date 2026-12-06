-- Prove2me | Theorems.hex_8f.hex_6a.Thm_GlobalTheory_EtaleUnif_exists_poly_simple_zero_dvd_vanishing
-- name    : GlobalTheory.EtaleUnif.exists_poly_simple_zero_dvd_vanishing
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:06:55.699015+00:00
-- url     : https://prove2.me/theorems/8f6a3550-b492-5c26-b681-d48d72d68d02
-- title:
--   Etale Unif: exists poly simple zero dvd vanishing
-- statement:
--   The Etale Unif construction uses the exists poly simple zero dvd vanishing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaximalIdealGeneratedByPoly.lean#L15-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaximalIdealGeneratedByPoly.lean#L15-L48

import Mathlib
import Definitions.hex_14.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemChart
import Definitions.hex_7c.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalIdealGeneratedByPoly
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.EtaleUnif
open Polynomial

theorem GlobalTheory.EtaleUnif.exists_poly_simple_zero_dvd_vanishing {k K : Type} [CommRing k] [IsDomain k] [Field K] [Algebra k K]
    [IsFractionRing k K] [Algebra K ℂ] (w : ℂ) :
    ∃ P : k[X], aeval w (P.map (algebraMap k K)) = 0 ∧
      (P = 0 ∨ aeval w (P.derivative.map (algebraMap k K)) ≠ 0) ∧
      ∀ g : k[X], aeval w (g.map (algebraMap k K)) = 0 →
        ∃ d : k, d ≠ 0 ∧ ∃ h : k[X], C d * g = P * h := by sorry
