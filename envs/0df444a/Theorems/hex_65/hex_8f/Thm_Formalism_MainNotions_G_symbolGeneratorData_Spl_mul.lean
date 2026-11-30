-- Prove2me | Theorems.hex_65.hex_8f.Thm_Formalism_MainNotions_G_symbolGeneratorData_Spl_mul
-- name    : Formalism.MainNotions.G.symbolGeneratorData.Spl_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:42:09.63959+00:00
-- url     : https://prove2.me/theorems/658f2ee1-bd81-4ecb-bb45-f19fc3273281
-- title:
--   symbol Generator Data: Spl mul
-- statement:
--   The symbol Generator Data construction uses the Spl mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/SymbolGeneratorData.lean#L70-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/SymbolGeneratorData.lean#L70-L75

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

theorem Formalism.MainNotions.G.symbolGeneratorData.Spl_mul {π a b f g : A} (hπ : π ∈ S) (ha : a ∈ S) (hb : b ∈ S) (hf : Spl S π a f) (hg : Spl S π b g) :
    Spl S π (a * b) (f * g) := by sorry
