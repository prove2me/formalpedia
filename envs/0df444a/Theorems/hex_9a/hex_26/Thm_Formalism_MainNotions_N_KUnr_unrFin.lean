-- Prove2me | Theorems.hex_9a.hex_26.Thm_Formalism_MainNotions_N_KUnr_unrFin
-- name    : Formalism.MainNotions.N.KUnr.unrFin
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T18:47:40.142186+00:00
-- url     : https://prove2.me/theorems/9a26962c-bdba-5fe5-bc27-25393a529f51
-- title:
--   KUnr: unr Fin
-- statement:
--   The KUnr construction uses the unr Fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/LocRepTriv.lean#L99-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/LocRepTriv.lean#L99-L100

import Definitions.hex_da.hex_37.Def_Formalism_AdmissibleDesigns_ExistsUnrDec
import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_95.hex_4b.Def_Formalism_AdmissibleDesigns_LocRepTriv
import Theorems.hex_fb.hex_38.Thm_Formalism_MainNotions_N_KFin_unrFin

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
open Formalism.BasicNotions Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KUnr
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i) (δO : D.nd.O i)

theorem Formalism.MainNotions.N.KUnr.unrFin (hA : EmbeddingTypes.UnramifiedTrivialH1f i dc) : KHf.UnrFin i dc δO (KFin.uz i dc δO) := by sorry
