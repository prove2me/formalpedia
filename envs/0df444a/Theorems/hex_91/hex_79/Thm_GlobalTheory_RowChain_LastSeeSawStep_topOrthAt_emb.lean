-- Prove2me | Theorems.hex_91.hex_79.Thm_GlobalTheory_RowChain_LastSeeSawStep_topOrthAt_emb
-- name    : GlobalTheory.RowChain.LastSeeSawStep.topOrthAt_emb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:57:50.637616+00:00
-- url     : https://prove2.me/theorems/91793cca-5351-5ac1-b985-908a72b9ba09
-- title:
--   Last See Saw Step: top Orth At emb
-- statement:
--   The Last See Saw Step construction uses the top Orth At emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TopOrthAtEmb.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TopOrthAtEmb.lean#L23-L26

import Mathlib
import Definitions.hex_18.hex_92.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TopOrthEmb
import Definitions.hex_b9.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittRankZeroEmbeddingMemLatticeCongruenceIff
import Definitions.hex_a2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaGridLastRowColumnCharactersDiffer
import Definitions.hex_e9.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastSeeSawThetaIdentity
import Definitions.hex_9b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawWeilBiActionCommutes
import Definitions.hex_8a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastSeeSawDatumIsTwoVariableThetaFunction
import Definitions.hex_f2.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilRepRankZeroWittEmbeddingValueAtZero
import Definitions.hex_15.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsWeilDatumHermitianPair
import Definitions.hex_89.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_VacuumRestrictionRankZero
import Definitions.hex_9b.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsHeckeCharRestrictionEtaInv
import Definitions.hex_b8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilDatumDescendsToWittCore
import Definitions.hex_e3.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TopOrthAtEmb
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR Formalism.IndefR.Links GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.ChiGrid GlobalTheory.Unf GlobalTheory.FunObj GlobalTheory.RowUnf GlobalTheory.RowChain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.RowChain GlobalTheory.RowChain.LastSeeSawStep
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts}

theorem GlobalTheory.RowChain.LastSeeSawStep.topOrthAt_emb (G : GridData L sc) {n : ℕ} (h : D.R.m = n) (h' : GA D (G.V (.grid D.R.m D.R.m))) :
    (topOrthAt G h).emb (h', 1) = topEmb G h h' := by sorry
