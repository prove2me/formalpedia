-- Prove2me | Theorems.hex_d3.hex_9e.Thm_GlobalTheory_CompanionTheory_EtChern_restrict_id_pull
-- name    : GlobalTheory.CompanionTheory.EtChern.restrict_id_pull
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T10:44:10.08826+00:00
-- url     : https://prove2.me/theorems/d39ea1ba-2bcc-5554-a06a-06c947399f1b
-- title:
--   Et Chern: restrict id pull
-- statement:
--   The Et Chern construction uses the restrict id pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChernClassUniqueOfLiftAndLog.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChernClassUniqueOfLiftAndLog.lean#L8-L12

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_b0.hex_22.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChernClassUniqueOfLiftAndLog
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EtChern

theorem GlobalTheory.CompanionTheory.EtChern.restrict_id_pull {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] (F : C ⥤ ModuleCat.{0} R) (x : H (𝟭 C ⋙ F) 2) (x' : H F 2)
    (h : x = (Mor.restrict F (𝟭 C)).pull 2 x') : x = x' := by sorry
