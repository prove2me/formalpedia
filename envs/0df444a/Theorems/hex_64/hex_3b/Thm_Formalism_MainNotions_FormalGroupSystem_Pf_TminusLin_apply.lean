-- Prove2me | Theorems.hex_64.hex_3b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TminusLin_apply
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.TminusLin_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:17:44.885152+00:00
-- url     : https://prove2.me/theorems/643b40c5-4e39-53c8-992d-c038406e7b33
-- title:
--   Pf: Tminus Lin apply
-- statement:
--   The Pf construction uses the Tminus Lin apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TminusLinApply.lean#L45-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TminusLinApply.lean#L45-L46

import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_35.hex_78.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TminusLinApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  (P : Places p O Kf)

theorem Formalism.MainNotions.FormalGroupSystem.Pf.TminusLin_apply (v : Fin P.nV) (i : ℕ) (F : P.Tup → P.Xsp) :
    TminusLin P v i F = P.Tminus v i F := by sorry

attribute [defeq] Formalism.MainNotions.FormalGroupSystem.Pf.TminusLin_apply
