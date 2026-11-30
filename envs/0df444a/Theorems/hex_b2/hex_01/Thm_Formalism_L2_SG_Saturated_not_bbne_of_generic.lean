-- Prove2me | Theorems.hex_b2.hex_01.Thm_Formalism_L2_SG_Saturated_not_bbne_of_generic
-- name    : Formalism.L2.SG.Saturated.not_bbne_of_generic
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:43:55.375515+00:00
-- url     : https://prove2.me/theorems/b2016ddf-13ee-5236-b23f-5ef49f00a9a2
-- title:
--   Saturated: not bbne of generic
-- statement:
--   The Saturated construction uses the not bbne of generic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/Saturated.lean#L451-L456
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/Saturated.lean#L451-L456

import Mathlib
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Saturated
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D} {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}

theorem Formalism.L2.SG.Saturated.not_bbne_of_generic (hrows : IsRowReps D F0 what₂) (hBF : BBFun D u u')
    {t : Term D u u' F0 what₂} (hg : t.generic) (p : HeightOneSpectrum (𝓞 D.host.F)) : ¬ termBBne t p := by sorry
