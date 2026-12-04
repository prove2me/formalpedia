-- Prove2me | Theorems.hex_b7.hex_31.Thm_P2M_GlobalTheory_CompanionTheory_FirstChernComparison_pull_transport__239a37fd4e90
-- name    : P2M_GlobalTheory_CompanionTheory_FirstChernComparison_pull_transport__239a37fd4e90
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T07:31:38.023483+00:00
-- url     : https://prove2.me/theorems/b731a02f-bb8d-5b42-8a3e-48ce8c8e8201
-- title:
--   P2 M Global Theory Companion Theory First Chern Comparison pull transport  239a37fd4e90: P2 M Global Theory Companion Theory First Chern Comparison pull transport  239a37fd4e90
-- statement:
--   The P2 M Global Theory Companion Theory First Chern Comparison pull transport  239a37fd4e90 construction uses the P2 M Global Theory Companion Theory First Chern Comparison pull transport  239a37fd4e90 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PullTransport.lean#L16-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PullTransport.lean#L16-L24

import Mathlib
import Definitions.hex_6e.hex_25.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_CompatH
import Definitions.hex_d5.hex_1f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_IsFirstChernClassOfLineBundle
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_d8.hex_48.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitsAbs
import Definitions.hex_64.hex_a9.Def_BuildAid_D3
import Definitions.hex_23.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullTransport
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
universe w w' u₁ v₁ u₂ v₂ u₃ v₃

theorem P2M_GlobalTheory_CompanionTheory_FirstChernComparison_pull_transport__239a37fd4e90 {R : Type} [CommRing R] {Th : Type u₁} [Category.{v₁} Th] {Ec : Type u₂} [Category.{v₂} Ec]
    {C : Type u₃} [Category.{v₃} C]  (F : Th ⥤ ModuleCat.{w} R) (F' : Ec ⥤ ModuleCat.{w'} R) (m : CH.Mor F F' (RingHom.id R)) (G : C ⥤ Ec)
    (x : CH.H F 2) {Pc : CH.Cn ((G ⋙ m.G) ⋙ F) 2 → Prop} (h : ∃ (c : CH.Cn ((G ⋙ m.G) ⋙ F) 2) (hc : CH.d _ 2 c = 0), (CH.cx _).cls c hc = (CH.Mor.restrict F (G ⋙ m.G)).pull 2 x ∧ Pc c)
    (P : CH.Cn (G ⋙ F') 2 → Prop) (hP : ∀ z : CH.Cn (G ⋙ F') 2, ∀ c, (∀ s, z s = m.τ _ (c s)) → Pc c → P z) :
    ∃ (z : CH.Cn (G ⋙ F') 2) (hz : CH.d (G ⋙ F') 2 z = 0), P z ∧
      (CH.cx _).cls z hz = (CH.Mor.restrict F' G).pull 2 (m.pull 2 x) := by sorry

alias «GlobalTheory».«CompanionTheory».«FirstChernComparison».«pull_transport'» := P2M_GlobalTheory_CompanionTheory_FirstChernComparison_pull_transport__239a37fd4e90
