-- Prove2me | Theorems.hex_60.hex_fd.Thm_GlobalTheory_SplitOfSquare_isSplitAt_of_isSquare
-- name    : GlobalTheory.SplitOfSquare.isSplitAt_of_isSquare
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:09:33.583721+00:00
-- url     : https://prove2.me/theorems/60fdfe4c-7377-58f3-b22f-0f576829b4d9
-- title:
--   Split Of Square: is Split At of is Square
-- statement:
--   The Split Of Square construction uses the is Split At of is Square property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ValuationComplexConjOfNotSplit.lean#L106-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ValuationComplexConjOfNotSplit.lean#L106-L151

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_3d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_WithZeroEqOfLeExpIff
import Definitions.hex_0d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValuationComplexConjOfNotSplit
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.UnitaryBC
open GlobalTheory GlobalTheory.SplitOfSquare

theorem GlobalTheory.SplitOfSquare.isSplitAt_of_isSquare : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (a : maximalRealSubfield L) (δ : L), δ ^ 2 = a → δ ∉ maximalRealSubfield L → ∀ w : HeightOneSpectrum (𝓞 L), IsSquare (algebraMap (maximalRealSubfield L) ((w.under (𝓞 (maximalRealSubfield L))).adicCompletion (maximalRealSubfield L)) a) → IsSplitAt w := by sorry
