-- Prove2me | Theorems.hex_57.hex_29.Thm_GlobalTheory_OneMeasDim_two_mul_card_pairs_le
-- name    : GlobalTheory.OneMeasDim.two_mul_card_pairs_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T13:22:25.092614+00:00
-- url     : https://prove2.me/theorems/57295381-f8fc-56b1-9a42-4793325e2d50
-- title:
--   One Meas Dim: two mul card pairs le
-- statement:
--   The One Meas Dim construction uses the two mul card pairs le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogLowestKTypeWeylDimensionLeOfSizeBounds.lean#L10-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogLowestKTypeWeylDimensionLeOfSizeBounds.lean#L10-L18

import Mathlib
import Definitions.hex_a1.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasAtOf
import Definitions.hex_c9.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogLowestKTypeWeylDimensionLeOfSizeBounds
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Pj Formalism.IndefR.Links Formalism.IndefR.FWT
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.BigTop GlobalTheory.CovTop GlobalTheory.CovTop.MeasRd
open Formalism.MainNotions
open MeasureTheory Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR.Mult Formalism.BasicNotions.TH Formalism.L2.Theta
open GlobalTheory GlobalTheory.OneMeasDim

theorem GlobalTheory.OneMeasDim.two_mul_card_pairs_le (p : ℕ) :
    2 * ∑ i : Fin p, (Finset.univ.filter (fun j : Fin p => i < j)).card ≤ p ^ 2 := by sorry
