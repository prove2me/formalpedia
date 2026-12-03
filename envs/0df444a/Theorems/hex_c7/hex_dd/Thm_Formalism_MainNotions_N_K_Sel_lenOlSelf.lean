-- Prove2me | Theorems.hex_c7.hex_dd.Thm_Formalism_MainNotions_N_K_Sel_lenOlSelf
-- name    : Formalism.MainNotions.N.K.Sel.lenOlSelf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T18:40:37.614531+00:00
-- url     : https://prove2.me/theorems/c7dda287-324f-5480-93c4-e1f39a17cf28
-- title:
--   Sel: len Ol Self
-- statement:
--   The Sel construction uses the len Ol Self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/LengthSemilinear.lean#L355-L364
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/LengthSemilinear.lean#L355-L364

import Definitions.hex_5c.hex_d5.Def_Formalism_AdmissibleDesigns_HigherColumnInvariantsBound
import Definitions.hex_a6.hex_e2.Def_Formalism_AdmissibleDesigns_InertiaActsTrivially
import Definitions.hex_fe.hex_93.Def_Formalism_AdmissibleDesigns_SelfGood
import Definitions.hex_db.hex_f4.Def_Formalism_AdmissibleDesigns_LengthSemilinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.Sel
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
set_option synthInstance.maxHeartbeats 400000

theorem Formalism.MainNotions.N.K.Sel.lenOlSelf {D : D7} (i : D.nd.Loc) : LenOlSelf i := by sorry
