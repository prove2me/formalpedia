-- Prove2me | Theorems.hex_49.hex_f6.Thm_P2M_GlobalTheory_FinPl_GluedInt_mt_sec__36b5df67463c
-- name    : P2M_GlobalTheory_FinPl_GluedInt_mt_sec__36b5df67463c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T02:04:49.714487+00:00
-- url     : https://prove2.me/theorems/49f61833-d7ac-5c39-8cb9-88b41a262476
-- title:
--   P2 M Global Theory Fin Pl Glued Int mt sec  36b5df67463c: P2 M Global Theory Fin Pl Glued Int mt sec  36b5df67463c
-- statement:
--   The P2 M Global Theory Fin Pl Glued Int mt sec  36b5df67463c construction uses the P2 M Global Theory Fin Pl Glued Int mt sec  36b5df67463c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/GluedSplitPlaceLineCoordinateIntegral.lean#L16-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/GluedSplitPlaceLineCoordinateIntegral.lean#L16-L21

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_a0.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualSplitComponentIsLatticeStabilizerEq
import Definitions.hex_f8.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GluedSplitPlaceLineCoordinateIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.FinPl ValuativeRel IsLocalRing
open scoped TensorProduct Pointwise
open GlobalTheory.RootEx (embX)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.GluedInt
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_GlobalTheory_FinPl_GluedInt_mt_sec__36b5df67463c (p : SplitPt D k) {S : HSp D} (h : GA D S) (u : Fin S.rank → k) :
    mt S h *ᵥ (fun i => p.sec (u i)) = fun i => p.sec (((mt S h).map p.pr *ᵥ u) i) := by sorry

alias «GlobalTheory».«FinPl».«GluedInt».«mt_sec'» := P2M_GlobalTheory_FinPl_GluedInt_mt_sec__36b5df67463c
