-- Prove2me | Theorems.hex_b1.hex_bb.Thm_GlobalTheory_HaarSB_integrable_of_SB
-- name    : GlobalTheory.HaarSB.integrable_of_SB
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:38:30.279769+00:00
-- url     : https://prove2.me/theorems/b1bb49e5-248b-56b2-bfad-74e448f4dd1d
-- title:
--   Haar SB: integrable of SB
-- statement:
--   The Haar SB construction uses the integrable of SB property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTranslationInvariantFunctional.lean#L49-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTranslationInvariantFunctional.lean#L49-L50

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_ea.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalLagrangianInvariantForm
import Definitions.hex_09.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHeisenbergActsByLocalSchrodinger
import Definitions.hex_53.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzRestrictFinitePlaceMemSchwartzBruh
import Definitions.hex_38.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzSpaceTranslateMemOfMem
import Definitions.hex_c0.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensFormBox
import Definitions.hex_97.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranslationInvariantFunctional
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.LatVac
open scoped Matrix GlobalTheory.VacAny
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.HaarSB
variable (G : Type) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [T2Space G]
  [LocallyCompactSpace G]
attribute [local instance] measG
variable {G}

theorem GlobalTheory.HaarSB.integrable_of_SB {f : G → ℂ} (hf : f ∈ SB G) : Integrable f (Measure.addHaar : Measure G) := by sorry
