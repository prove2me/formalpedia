-- Prove2me | Theorems.hex_4d.hex_13.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_geC_of
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.ea_geC_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:25:06.647814+00:00
-- url     : https://prove2.me/theorems/4d13a341-8168-573b-a770-6f09a6d61de7
-- title:
--   Pf: ea ge C of
-- statement:
--   The Pf construction uses the ea ge C of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EntryAOneParity.lean#L80-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EntryAOneParity.lean#L80-L86

import Definitions.hex_51.hex_6c.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_AuxUOfFirstTheoremPlaceBound
import Definitions.hex_2b.hex_f9.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EntryAOneParity
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime] {X : Sys p}

theorem Formalism.MainNotions.FormalGroupSystem.Pf.ea_geC_of (Y : Pend X) {K' : Type} [Field K'] [Algebra Y.Kc K'] (R' : Subring K')
    (htr : ∀ x : Y.Kc, algebraMap Y.Kc K' x ∈ R' ↔ x ∈ Y.Oc) {x : Y.Kc} {g : ℝ}
    (h : ea_geR p R' (algebraMap Y.Kc K' x) g) : Y.geC x g := by sorry
