-- Prove2me | Theorems.hex_9d.hex_32.Thm_PositivityTheory_Rg_Sw_SP_divZ_C_mul
-- name    : PositivityTheory.Rg.Sw.SP.divZ_C_mul
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T04:59:20.929409+00:00
-- url     : https://prove2.me/theorems/9d32d073-7fe1-4a49-ac3d-d9bd928b3e4b
-- title:
--   SP: div Z C mul
-- statement:
--   The SP construction uses the div Z C mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/MinorFormulas/MinorZ.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/MinorFormulas/MinorZ.lean#L10-L14

import Mathlib
import Definitions.hex_85.hex_a6.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MinorFormulas_CayDivOf
import Definitions.hex_63.hex_69.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MinorFormulas_MinorZ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.SP
open Polynomial

theorem PositivityTheory.Rg.Sw.SP.divZ_C_mul {n : ℕ} (i : ℕ) (p : Polynomial ℂ) (R : Fm n) (h : (X : Polynomial ℂ) ^ i ∣ p) :
    DivZ i (MvPolynomial.C p * R) := by sorry
