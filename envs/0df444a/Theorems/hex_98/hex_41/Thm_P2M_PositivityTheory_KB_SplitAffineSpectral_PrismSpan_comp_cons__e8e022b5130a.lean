-- Prove2me | Theorems.hex_98.hex_41.Thm_P2M_PositivityTheory_KB_SplitAffineSpectral_PrismSpan_comp_cons__e8e022b5130a
-- name    : P2M_PositivityTheory_KB_SplitAffineSpectral_PrismSpan_comp_cons__e8e022b5130a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:56:28.229461+00:00
-- url     : https://prove2.me/theorems/98416a97-14e6-5e69-b37b-3ef9096974f2
-- title:
--   P2 M Positivity Theory KB Split Affine Spectral Prism Span comp cons  e8e022b5130a: P2 M Positivity Theory KB Split Affine Spectral Prism Span comp cons  e8e022b5130a
-- statement:
--   The P2 M Positivity Theory KB Split Affine Spectral Prism Span comp cons  e8e022b5130a construction uses the P2 M Positivity Theory KB Split Affine Spectral Prism Span comp cons  e8e022b5130a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/AffineSplittingSpan/SpanPrism.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/AffineSplittingSpan/SpanPrism.lean#L22-L24

import Mathlib
import Definitions.hex_7a.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_Transfer
import Definitions.hex_71.hex_d6.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DcCons
import Definitions.hex_17.hex_dd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_SpanPrism
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SplitAffineSpectral PositivityTheory.KB.SplitAffineSpectral.PrismSpan
open PositivityTheory.KB.SplitAffineSpectral
variable {Y : Type}

theorem P2M_PositivityTheory_KB_SplitAffineSpectral_PrismSpan_comp_cons__e8e022b5130a {Z : Type} (φ : Y → Z) {n : ℕ} (a : Y) (w : Fin n → Y) :
    (fun i => φ ((Fin.cons a w : Fin (n + 1) → Y) i)) = Fin.cons (φ a) (fun i => φ (w i)) := by sorry

alias «PositivityTheory».«KB».«SplitAffineSpectral».«PrismSpan».«comp_cons'» := P2M_PositivityTheory_KB_SplitAffineSpectral_PrismSpan_comp_cons__e8e022b5130a
