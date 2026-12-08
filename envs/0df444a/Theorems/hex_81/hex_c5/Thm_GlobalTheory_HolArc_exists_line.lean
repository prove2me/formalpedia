-- Prove2me | Theorems.hex_81.hex_c5.Thm_GlobalTheory_HolArc_exists_line
-- name    : GlobalTheory.HolArc.exists_line
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T17:39:50.77683+00:00
-- url     : https://prove2.me/theorems/81c5c2cd-5eb0-596b-a420-e6d99677baa0
-- title:
--   Hol Arc: exists line
-- statement:
--   The Hol Arc construction uses the exists line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHolomorphicArcSmoothAlgebraNonvanishing.lean#L35-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHolomorphicArcSmoothAlgebraNonvanishing.lean#L35-L61

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_c4.hex_de.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_ExistsHolomorphicFamily
import Definitions.hex_2f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHolomorphicArcSmoothAlgebraNonvanishing
import Theorems.hex_c4.hex_e2.Thm_GlobalTheory_UU_Transl_exists_line

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HolArc

theorem GlobalTheory.HolArc.exists_line (m : ℕ) (q : MvPolynomial (Fin m) ℂ) (hq : q ≠ 0) (b₀ : Fin m → ℂ) :
    ∃ (v : Fin m → ℂ) (ρ : ℝ), 0 < ρ ∧
      ∀ u ∈ Metric.ball (0 : ℂ) ρ, u ≠ 0 → MvPolynomial.eval (b₀ + u • v) q ≠ 0 := by sorry
