-- Prove2me | Theorems.hex_c0.hex_30.Thm_Formalism_MainNotions_N_K_colIdx_inj
-- name    : Formalism.MainNotions.N.K.colIdx_inj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T18:36:10.061815+00:00
-- url     : https://prove2.me/theorems/c0307ac6-247f-52dc-856b-cfc4b1d22189
-- title:
--   K: col Idx inj
-- statement:
--   The K construction uses the col Idx inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/NonemptyPl.lean#L49-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/NonemptyPl.lean#L49-L58

import Definitions.hex_b7.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingDataOfIdempotents
import Definitions.hex_ee.hex_40.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_GaloisTheoremThirdForms
import Definitions.hex_90.hex_e4.Def_Formalism_AdmissibleDesigns_NonemptyPl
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.MainNotions Formalism.MainNotions.N
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i)

theorem Formalism.MainNotions.N.K.colIdx_inj : Function.Injective (colIdx i dc) := by sorry
