-- Prove2me | Theorems.hex_cb.hex_d7.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_degOther_mono
-- name    : Formalism.MainNotions.G.symbolGeneratorData.dv_degOther_mono
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:57:17.075077+00:00
-- url     : https://prove2.me/theorems/cbd769c0-1e57-5285-88d6-9821836dff3e
-- title:
--   symbol Generator Data: dv deg Other mono
-- statement:
--   The symbol Generator Data construction uses the dv deg Other mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/DvDegOtherMono.lean#L163-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/DvDegOtherMono.lean#L163-L170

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

theorem Formalism.MainNotions.G.symbolGeneratorData.dv_degOther_mono (LL : Letters ι) (S : Set ι) (A : Fin r → ι) (d d' : ι → ℕ) (h : ∀ i, d' i ≤ d i) :
    otherVectorDegree LL S A d' ≤ otherVectorDegree LL S A d := by sorry
