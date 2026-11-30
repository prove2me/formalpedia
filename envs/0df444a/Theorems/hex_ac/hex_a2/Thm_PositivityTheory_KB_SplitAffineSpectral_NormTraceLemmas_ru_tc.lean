-- Prove2me | Theorems.hex_ac.hex_a2.Thm_PositivityTheory_KB_SplitAffineSpectral_NormTraceLemmas_ru_tc
-- name    : PositivityTheory.KB.SplitAffineSpectral.NormTraceLemmas.ru_tc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:43:49.752189+00:00
-- url     : https://prove2.me/theorems/aca28bfc-af9e-546c-85de-a9b7882db6f5
-- title:
--   Norm Trace Lemmas: ru tc
-- statement:
--   The Norm Trace Lemmas construction uses the ru tc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/AffineSplittingSpan/E2VanishingOtherColumnsOfColKillP.lean#L24-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/AffineSplittingSpan/E2VanishingOtherColumnsOfColKillP.lean#L24-L43

import Definitions.hex_13.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_HhZero
import Definitions.hex_3a.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_E2VanishingOtherColumnsOfColKillP
import Theorems.hex_a3.hex_f7.Thm_PositivityTheory_KB_SplitAffineSpectral_NormTraceLemmas_PInv_dv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SplitAffineSpectral PositivityTheory.KB.SplitAffineSpectral.NormTraceLemmas
open PrismSpan
variable {P Q : Type} [Group P] [Group Q]
variable (pr : P →* Q) (s : Q →* P) (hs : ∀ g, pr (s g) = g) (u : Q) (hu : ∀ g, g * u = u * g)
include hs hu

theorem PositivityTheory.KB.SplitAffineSpectral.NormTraceLemmas.ru_tc {a b : ℕ} {z : Bi P Q a (b + 2)} (hz : PInv pr z) (hdz : dv z = 0) :
    Ru u z - Tc (s u) z = dv (Tc (s u) (Hv (s u)⁻¹ z)) := by sorry
