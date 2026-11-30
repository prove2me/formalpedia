-- Prove2me | Theorems.hex_55.hex_57.Thm_Formalism_MainNotions_Pf14_Del_hom
-- name    : Formalism.MainNotions.Pf14.Del_hom
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:36:34.923867+00:00
-- url     : https://prove2.me/theorems/55577c14-fbeb-5bf9-8f11-d52bade3105a
-- title:
--   Pf14: Del hom
-- statement:
--   The Pf14 construction uses the Del hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/SPtrueHom.lean#L63-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/SPtrueHom.lean#L63-L71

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
variable (p n' : ℕ) [Fact p.Prime] [NeZero n'] (O : Type) [CommRing O] [IsDomain O] [Algebra (WF p n') O]
variable {r k : ℕ} (F : Frames n' r)

theorem Formalism.MainNotions.Pf14.Del_hom (g : Matrix (Fin k) (Fin k) (WF p n')) (j : ℤ) :
    Del p n' O F g j ∈ Pol (KK O) k (eDel p n' F j) := by sorry
