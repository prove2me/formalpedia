-- Prove2me | Theorems.hex_83.hex_de.Thm_Formalism_MainNotions_Pf14_pol_prod
-- name    : Formalism.MainNotions.Pf14.pol_prod
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:18:48.326746+00:00
-- url     : https://prove2.me/theorems/83de5c94-ac46-5bda-8f89-0b43963c7269
-- title:
--   Pf14: pol prod
-- statement:
--   The Pf14 construction uses the pol prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/SPtrueHom.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/SPtrueHom.lean#L17-L19

import Definitions.hex_42.hex_d0.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_SymbolRealisableBound
import Definitions.hex_7f.hex_fe.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EvensBeforePairwise
import Definitions.hex_16.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_DvDegOtherMono
import Definitions.hex_7a.hex_5f.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_SPtrueHom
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
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.MainNotions.Pf14.pol_prod {α : Type} (s : Finset α) (f : α → MvPolynomial (ι × Fin n) R) (e : α → ι → ℕ)
    (h : ∀ a ∈ s, f a ∈ Pol R n (e a)) : ∏ a ∈ s, f a ∈ Pol R n (∑ a ∈ s, e a) := by sorry
