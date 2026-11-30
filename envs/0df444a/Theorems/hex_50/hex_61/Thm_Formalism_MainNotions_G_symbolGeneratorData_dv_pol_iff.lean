-- Prove2me | Theorems.hex_50.hex_61.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_pol_iff
-- name    : Formalism.MainNotions.G.symbolGeneratorData.dv_pol_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T10:26:17.298315+00:00
-- url     : https://prove2.me/theorems/50612b23-d58b-4d74-96f1-232663b96245
-- title:
--   symbol Generator Data: dv pol iff
-- statement:
--   The symbol Generator Data construction uses the dv pol iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/DvDegOtherMono.lean#L15-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/DvDegOtherMono.lean#L15-L28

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
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.MainNotions.G.symbolGeneratorData.dv_pol_iff (F : MvPolynomial (ι × Fin n) R) (d : ι → ℕ) :
    F ∈ Pol R n d ↔ IsWeightedHomogeneous (letterWeight (ι := ι) (n := n)) F d := by sorry
