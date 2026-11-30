-- Prove2me | Theorems.hex_72.hex_a1.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_detA_ne
-- name    : Formalism.MainNotions.G.symbolGeneratorData.dv_detA_ne
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:57:12.637996+00:00
-- url     : https://prove2.me/theorems/72a1db1b-2f18-5861-9655-12dd7b21b9e1
-- title:
--   symbol Generator Data: dv det A ne
-- statement:
--   The symbol Generator Data construction uses the dv det A ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/DvDegOtherMono.lean#L112-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/DvDegOtherMono.lean#L112-L122

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_16.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_DvDegOtherMono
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
variable {R0 : Type} [CommRing R0] [IsDomain R0] {ι : Type} [Fintype ι] {r : ℕ} [NeZero r]

theorem Formalism.MainNotions.G.symbolGeneratorData.dv_detA_ne (A : Fin r → ι) (hinj : Function.Injective A) : letterDeterminant R0 A ≠ 0 := by sorry
