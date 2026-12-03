-- Prove2me | Theorems.hex_89.hex_a2.Thm_Formalism_MainNotions_N_K_StD_unrFin_of
-- name    : Formalism.MainNotions.N.K.StD.unrFin_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T19:12:38.883933+00:00
-- url     : https://prove2.me/theorems/89a2da82-4739-59c5-a86b-e8df026f8dfe
-- title:
--   St D: unr Fin of
-- statement:
--   The St D construction uses the unr Fin of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/UnramifiedInputOfAdmitted.lean#L93-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/UnramifiedInputOfAdmitted.lean#L93-L105

import Definitions.hex_32.hex_7d.Def_Formalism_AdmissibleDesigns_RowDROfWpIso
import Definitions.hex_3c.hex_7d.Def_Formalism_AdmissibleDesigns_RhoContOf
import Definitions.hex_0b.hex_25.Def_Formalism_AdmissibleDesigns_RowTopOf
import Definitions.hex_95.hex_4b.Def_Formalism_AdmissibleDesigns_LocRepTriv
import Definitions.hex_04.hex_08.Def_Formalism_AdmissibleDesigns_UnramifiedInputOfAdmitted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core] [hH0Fin : Fact Formalism.MainNotions.N.K.H0.FinCore]
noncomputable section
open Finset Classical Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.StD
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i) (δO : D.nd.O i)

theorem Formalism.MainNotions.N.K.StD.unrFin_of (hA : UnrIn i dc) : KHf.UnrFin i dc δO (KFin.uz i dc δO) := by sorry
