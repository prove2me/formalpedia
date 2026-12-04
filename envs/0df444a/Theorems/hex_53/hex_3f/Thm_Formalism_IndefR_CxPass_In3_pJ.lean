-- Prove2me | Theorems.hex_53.hex_3f.Thm_Formalism_IndefR_CxPass_In3_pJ
-- name    : Formalism.IndefR.CxPass.In3.pJ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T17:50:22.708258+00:00
-- url     : https://prove2.me/theorems/533f1625-c224-57b2-b373-184618bdffc5
-- title:
--   In3: p J
-- statement:
--   The In3 construction uses the p J property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RhoSpec.lean#L223-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RhoSpec.lean#L223-L225

import Mathlib
import Definitions.hex_9f.hex_79.Def_Formalism_LocalToGlobal_IndefiniteReal_InBlock
import Definitions.hex_6c.hex_72.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassRep
import Definitions.hex_8d.hex_66.Def_Formalism_LocalToGlobal_IndefiniteReal_RhoSpec
import Theorems.hex_20.hex_e4.Thm_Formalism_IndefR_CxPass_In_pJ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx Formalism.L2.GlobalTheoryTheory.DivPassage
open Formalism.IndefR.CxPass.In3
open Formalism.IndefR.CxPass.PassRep Formalism.IndefR.CxPass.PassRep3
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ}
  (I : In3 K G Pl0 I0 Ty T m)

theorem Formalism.IndefR.CxPass.In3.pJ : I.PJ := by sorry
