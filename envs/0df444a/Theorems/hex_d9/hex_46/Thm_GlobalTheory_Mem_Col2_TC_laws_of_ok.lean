-- Prove2me | Theorems.hex_d9.hex_46.Thm_GlobalTheory_Mem_Col2_TC_laws_of_ok
-- name    : GlobalTheory.Mem.Col2.TC.laws_of_ok
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:15:33.719485+00:00
-- url     : https://prove2.me/theorems/d9465bdf-8ed5-56cf-bd0c-ded39e8b7aa9
-- title:
--   TC: laws of ok
-- statement:
--   The TC construction uses the laws of ok property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LawsOfOk.lean#L17-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LawsOfOk.lean#L17-L35

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_f9.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LawsAll
import Definitions.hex_bc.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnChainsSatisfyConditionsStatement
import Definitions.hex_4d.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelPrimeDataOkOfTrueColumnChoicesStatement
import Definitions.hex_9f.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnsPeriodMapDatumOkAndOverLevelPrimeStatement
import Definitions.hex_ea.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroClassesBijectiveSameDecoStatement
import Definitions.hex_4d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LawsOfOk
import Theorems.hex_c4.hex_f0.Thm_GlobalTheory_Mem_Col2_TDat_laws_of_ok

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC
set_option maxHeartbeats 1600000

theorem GlobalTheory.Mem.Col2.TC.laws_of_ok : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → I.Laws := by sorry
