-- Prove2me | Theorems.hex_c3.hex_f2.Thm_GlobalTheory_FinPl_FrameLat_exists_gen
-- name    : GlobalTheory.FinPl.FrameLat.exists_gen
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T01:35:59.337205+00:00
-- url     : https://prove2.me/theorems/c3f26c57-d337-56a5-85ca-f1dfec7ce2a5
-- title:
--   Frame Lat: exists gen
-- statement:
--   The Frame Lat construction uses the exists gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SelfDualSplitComponentIsLatticeStabilizerEq.lean#L257-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SelfDualSplitComponentIsLatticeStabilizerEq.lean#L257-L269

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_f2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemHomLatticeCompletionIffSupportedMaps
import Definitions.hex_01.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatticeLocalEqIntegralAlmostAll
import Definitions.hex_70.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PlaceIdempotentActsOnSupportedAndOff
import Definitions.hex_a0.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualSplitComponentIsLatticeStabilizerEq
import Theorems.hex_b4.hex_7c.Thm_GlobalTheory_AutFunCounterexample_exists_gen
import Theorems.hex_11.hex_35.Thm_P2M_Formalism_BasicNotions_Examples__Tame_exists_gen_d76d46e0bcba

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel ValuativeRel Matrix NumberField
open scoped Pointwise TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.FrameLat
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : SplitPt D k)
variable {p} {S : HSp D} {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.FinPl.FrameLat.exists_gen {L : Lat S} (hL : IsSelfDualC S L) :
    ∃ (m : ℕ) (s : Fin m → Fin S.rank → D.host.E) (c : Fin m → (Fin S.rank → k) → k), (∀ l, s l ∈ L) ∧
      (∀ u, u = ∑ l, c l u • fun a => p.pr (incA D (s l a))) ∧
      ∀ u : Fin S.rank → k, (fun i => p.sec (u i)) ∈ latV S L (· = p.v) → ∀ l, c l u ∈ 𝒪[k] := by sorry
