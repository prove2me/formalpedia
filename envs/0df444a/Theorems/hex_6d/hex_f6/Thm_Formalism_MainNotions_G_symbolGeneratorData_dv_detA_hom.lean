-- Prove2me | Theorems.hex_6d.hex_f6.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_detA_hom
-- name    : Formalism.MainNotions.G.symbolGeneratorData.dv_detA_hom
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:01:53.675811+00:00
-- url     : https://prove2.me/theorems/6df62b98-f8fa-41c4-b73c-5e4f74b2c6e6
-- title:
--   symbol Generator Data: dv det A hom
-- statement:
--   The symbol Generator Data construction uses the dv det A hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/DvDegOtherMono.lean#L84-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/DvDegOtherMono.lean#L84-L104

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
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] {r : ℕ}

theorem Formalism.MainNotions.G.symbolGeneratorData.dv_detA_hom (A : Fin r → ι) : letterDeterminant R A ∈ Pol R r (dv_eA A) := by sorry
