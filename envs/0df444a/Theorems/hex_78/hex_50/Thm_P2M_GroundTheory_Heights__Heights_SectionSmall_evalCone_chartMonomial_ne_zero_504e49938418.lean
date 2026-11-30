-- Prove2me | Theorems.hex_78.hex_50.Thm_P2M_GroundTheory_Heights__Heights_SectionSmall_evalCone_chartMonomial_ne_zero_504e49938418
-- name    : P2M_GroundTheory_Heights__Heights_SectionSmall_evalCone_chartMonomial_ne_zero_504e49938418
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T04:37:30.669827+00:00
-- url     : https://prove2.me/theorems/7850d040-077d-457e-9bea-9ca5ffdd3b3d
-- title:
--   P2 M Ground Theory Heights  Heights Section Small eval Cone chart Monomial ne zero 504e49938418: P2 M Ground Theory Heights  Heights Section Small eval Cone chart Monomial ne zero 504e49938418
-- statement:
--   The P2 M Ground Theory Heights  Heights Section Small eval Cone chart Monomial ne zero 504e49938418 construction uses the P2 M Ground Theory Heights  Heights Section Small eval Cone chart Monomial ne zero 504e49938418 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/PSectionSmall.lean#L52-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/PSectionSmall.lean#L52-L55

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_da.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PSectionSmall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
open GroundTheory.Heights₂.Heights.SectionSmall
omit [DecidableEq ι]

theorem P2M_GroundTheory_Heights__Heights_SectionSmall_evalCone_chartMonomial_ne_zero_504e49938418 {z : Cone n ℂ} {c : (k : ι) → Fin (n k + 1)}
    (hc : ∀ k, z k (c k) ≠ 0) (d : ι → ℕ) : evalCone z (chartMonomial c d) ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SectionSmall».«evalCone_chartMonomial_ne_zero» := P2M_GroundTheory_Heights__Heights_SectionSmall_evalCone_chartMonomial_ne_zero_504e49938418
