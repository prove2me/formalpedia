-- Prove2me | Theorems.hex_70.hex_62.Thm_GlobalTheory_CompanionTheory_FirstChernComparison_pull_transport
-- name    : GlobalTheory.CompanionTheory.FirstChernComparison.pull_transport
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T07:16:37.971719+00:00
-- url     : https://prove2.me/theorems/70625b79-8623-5e11-9896-6f0a59d517fe
-- title:
--   First Chern Comparison: pull transport
-- statement:
--   The First Chern Comparison construction uses the pull transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitsAbs.lean#L20-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitsAbs.lean#L20-L38

import Mathlib
import Definitions.hex_6e.hex_25.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_CompatH
import Definitions.hex_d5.hex_1f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_IsFirstChernClassOfLineBundle
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_d8.hex_48.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitsAbs
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FirstChernComparison
open CrystallineSemistableComparison.CH
universe w w' u v u' v' u'' v''
variable {R : Type} [CommRing R] {Th : Type u} [Category.{v} Th] {Ec : Type u'} [Category.{v'} Ec]
  {C : Type u''} [Category.{v''} C]

theorem GlobalTheory.CompanionTheory.FirstChernComparison.pull_transport (F : Th ⥤ ModuleCat.{w} R) (F' : Ec ⥤ ModuleCat.{w'} R) (m : Mor F F' (RingHom.id R)) (G : C ⥤ Ec)
    (x : H F 2) (c : Cn ((G ⋙ m.G) ⋙ F) 2) (hc : d _ 2 c = 0)
    (h : (cx _).cls c hc = (Mor.restrict F (G ⋙ m.G)).pull 2 x) :
    ∃ hz : d (G ⋙ F') 2 (fun s => m.τ _ (c s)) = 0,
      (cx _).cls _ hz = (Mor.restrict F' G).pull 2 (m.pull 2 x) := by sorry
