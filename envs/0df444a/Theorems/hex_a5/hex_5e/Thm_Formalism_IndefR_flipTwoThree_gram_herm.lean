-- Prove2me | Theorems.hex_a5.hex_5e.Thm_Formalism_IndefR_flipTwoThree_gram_herm
-- name    : Formalism.IndefR.flipTwoThree.gram_herm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:13:29.967174+00:00
-- url     : https://prove2.me/theorems/a55e4d45-424d-5c7d-b51b-7cd4f2b4f1f7
-- title:
--   flip Two Three: gram herm
-- statement:
--   The flip Two Three construction uses the gram herm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/ExistsGADet.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/ExistsGADet.lean#L20-L21

import Definitions.hex_dc.hex_bc.Def_Formalism_LocalToGlobal_IndefiniteReal_WeilDatumUniqueOfDeterminants
import Definitions.hex_67.hex_6e.Def_Formalism_LocalToGlobal_IndefiniteReal_DeterminantProjection
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_75.hex_1e.Def_Formalism_LocalToGlobal_IndefiniteReal_ExistsGADet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Heis Formalism.IndefR.InjectiveDecompositionAction
  IsDedekindDomain NumberField Formalism.IndefR.DeterminantProjection Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism Formalism.IndefR Formalism.IndefR.flipTwoThree
variable {D : D7}

theorem Formalism.IndefR.flipTwoThree.gram_herm (V : HSp D) (i j : Fin V.rank) : sigE D (V.gram i j) = V.gram j i := by sorry
