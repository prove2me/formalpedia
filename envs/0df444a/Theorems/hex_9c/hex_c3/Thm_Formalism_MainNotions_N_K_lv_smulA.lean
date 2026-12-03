-- Prove2me | Theorems.hex_9c.hex_c3.Thm_Formalism_MainNotions_N_K_lv_smulA
-- name    : Formalism.MainNotions.N.K.lv_smulA
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T18:36:11.832152+00:00
-- url     : https://prove2.me/theorems/9cc33c3e-84ab-5e35-a81b-478814ff36a6
-- title:
--   K: lv smul A
-- statement:
--   The K construction uses the lv smul A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/RankReductionIdempotentOne.lean#L129-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/RankReductionIdempotentOne.lean#L129-L129

import Definitions.hex_ee.hex_40.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_GaloisTheoremThirdForms
import Definitions.hex_ea.hex_bc.Def_Formalism_AdmissibleDesigns_RankReductionIdempotentOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
open Finset Classical
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.SF
variable (O : Type) [CommRing O] {A : Type} [Ring A] [Algebra O A] (x : A)

theorem Formalism.MainNotions.N.K.lv_smulA (a : A) (p : LeftId O x) : lv O x (a • p) = a * lv O x p := by sorry
