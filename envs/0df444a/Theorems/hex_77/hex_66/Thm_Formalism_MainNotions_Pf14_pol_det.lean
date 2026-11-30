-- Prove2me | Theorems.hex_77.hex_66.Thm_Formalism_MainNotions_Pf14_pol_det
-- name    : Formalism.MainNotions.Pf14.pol_det
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:18:48.390808+00:00
-- url     : https://prove2.me/theorems/77664d45-9820-5e82-8861-875154ee13d4
-- title:
--   Pf14: pol det
-- statement:
--   The Pf14 construction uses the pol det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/SPtrueHom.lean#L21-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/SPtrueHom.lean#L21-L31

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

theorem Formalism.MainNotions.Pf14.pol_det {r : ℕ} (M : Matrix (Fin r) (Fin r) (MvPolynomial (ι × Fin n) R)) (e : Fin r → ι → ℕ)
    (h : ∀ l b, M l b ∈ Pol R n (e l)) : M.det ∈ Pol R n (∑ l, e l) := by sorry
