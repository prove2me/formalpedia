-- Prove2me | Theorems.hex_6e.hex_12.Thm_GlobalTheory_ClopenPush_normSec_up
-- name    : GlobalTheory.ClopenPush.normSec_up
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:50:15.293194+00:00
-- url     : https://prove2.me/theorems/6e12d6ff-6072-5c49-8fd7-b8669f2cf0dc
-- title:
--   Clopen Push: norm Sec up
-- statement:
--   The Clopen Push construction uses the norm Sec up property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormSecOfNot.lean#L85-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormSecOfNot.lean#L85-L87

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_4a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormSecOfNot
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Set Topology
open ReciprocityTheory.AnForm.M (LocPot)
open GlobalTheory GlobalTheory.ClopenPush
open scoped Classical
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (u : Y → X)
variable {u}
variable (hu : IsOpenEmbedding u) (hc : IsClosed (range u)) (P : LocPot Y) (s : Y → Y → ℂ)

theorem GlobalTheory.ClopenPush.normSec_up (y : Y) :
    GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions.normSec (pot u hu hc P) (sec u s) (u y) = GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions.normSec P s y := by sorry
