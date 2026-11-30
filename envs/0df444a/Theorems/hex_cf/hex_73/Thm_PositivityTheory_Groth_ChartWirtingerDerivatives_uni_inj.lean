-- Prove2me | Theorems.hex_cf.hex_73.Thm_PositivityTheory_Groth_ChartWirtingerDerivatives_uni_inj
-- name    : PositivityTheory.Groth.ChartWirtingerDerivatives.uni_inj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:41:15.314519+00:00
-- url     : https://prove2.me/theorems/cf73f865-53e4-46a5-bd13-f7d9f34b3f6b
-- title:
--   Chart Wirtinger Derivatives: uni inj
-- statement:
--   The Chart Wirtinger Derivatives construction uses the uni inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/GrothendieckRingPolynomial/TriSupportedLe.lean#L120-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/GrothendieckRingPolynomial/TriSupportedLe.lean#L120-L141

import Mathlib
import Definitions.hex_9e.hex_17.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_ProdList
import Definitions.hex_d3.hex_03.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_TriSupportedLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open PositivityTheory PositivityTheory.Groth PositivityTheory.Groth.ChartWirtingerDerivatives

theorem PositivityTheory.Groth.ChartWirtingerDerivatives.uni_inj {M I : Type*} (L : M ≃ I) (w : M → ℕ) (f : M → I →₀ ℤ)
    (h1 : ∀ m, f m (L m) = 1) (hlt : ∀ m n, f m (L n) ≠ 0 → m = n ∨ w m < w n) :
    Function.Injective (Finsupp.linearCombination ℤ f) := by sorry
