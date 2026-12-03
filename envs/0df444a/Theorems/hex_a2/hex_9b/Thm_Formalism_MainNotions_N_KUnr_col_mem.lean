-- Prove2me | Theorems.hex_a2.hex_9b.Thm_Formalism_MainNotions_N_KUnr_col_mem
-- name    : Formalism.MainNotions.N.KUnr.col_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T18:45:12.874733+00:00
-- url     : https://prove2.me/theorems/a29b6dea-a753-53b0-a767-62eba3d4d344
-- title:
--   KUnr: col mem
-- statement:
--   The KUnr construction uses the col mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/LocRepTriv.lean#L33-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/LocRepTriv.lean#L33-L38

import Definitions.hex_da.hex_37.Def_Formalism_AdmissibleDesigns_ExistsUnrDec
import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_95.hex_4b.Def_Formalism_AdmissibleDesigns_LocRepTriv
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

theorem Formalism.MainNotions.N.KUnr.col_mem (l : K.Col i dc) : K.plOf i dc (K.colIdx i dc l) ∈ dc.col := by sorry
