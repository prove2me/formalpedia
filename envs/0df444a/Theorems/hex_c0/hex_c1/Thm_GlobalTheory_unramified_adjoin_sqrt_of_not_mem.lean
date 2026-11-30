-- Prove2me | Theorems.hex_c0.hex_c1.Thm_GlobalTheory_unramified_adjoin_sqrt_of_not_mem
-- name    : GlobalTheory.unramified_adjoin_sqrt_of_not_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:39:26.303773+00:00
-- url     : https://prove2.me/theorems/c0c1bbdf-0625-54b8-a933-0be62e911bab
-- title:
--   Global Theory: unramified adjoin sqrt of not mem
-- statement:
--   The Global Theory construction uses the unramified adjoin sqrt of not mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/UnramifiedAdjoinSqrtOfNotMem.lean#L6-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/UnramifiedAdjoinSqrtOfNotMem.lean#L6-L64

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_28.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnramifiedAdjoinSqrtOfNotMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.UnitaryBC Polynomial

theorem GlobalTheory.unramified_adjoin_sqrt_of_not_mem : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (a : 𝓞 (maximalRealSubfield L)) (δ : L), δ ^ 2 = ((a : maximalRealSubfield L) : L) → δ ∉ maximalRealSubfield L → ∀ w : HeightOneSpectrum (𝓞 L), 2 * a ∉ (w.under (𝓞 (maximalRealSubfield L))).asIdeal → Algebra.IsUnramifiedAt (𝓞 (maximalRealSubfield L)) w.asIdeal := by sorry
