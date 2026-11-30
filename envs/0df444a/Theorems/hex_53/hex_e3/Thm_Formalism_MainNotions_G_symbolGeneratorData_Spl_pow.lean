-- Prove2me | Theorems.hex_53.hex_e3.Thm_Formalism_MainNotions_G_symbolGeneratorData_Spl_pow
-- name    : Formalism.MainNotions.G.symbolGeneratorData.Spl_pow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:55:52.269252+00:00
-- url     : https://prove2.me/theorems/53e3b79d-872f-5df2-88fd-1308fe4b8ac6
-- title:
--   symbol Generator Data: Spl pow
-- statement:
--   The symbol Generator Data construction uses the Spl pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/SymbolGeneratorData.lean#L57-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/SymbolGeneratorData.lean#L57-L66

import Definitions.hex_41.hex_30.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_PhProdShift
import Definitions.hex_ee.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_SymbolGeneratorData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {A : Type} [CommRing A] {O : Type} [CommRing O] [Algebra O A] (S : Subalgebra O A)

theorem Formalism.MainNotions.G.symbolGeneratorData.Spl_pow (π D h : A) (hπ : π ∈ S) (hD : D ∈ S) (hh : h ∈ S) (P n c : ℕ) (hP : 1 ≤ P) :
    Spl S (π ^ c) (D ^ (n - c)) ((D ^ P + π * h) ^ n) := by sorry
