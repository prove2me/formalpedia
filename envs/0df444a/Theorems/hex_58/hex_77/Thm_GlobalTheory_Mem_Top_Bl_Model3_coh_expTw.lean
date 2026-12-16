-- Prove2me | Theorems.hex_58.hex_77.Thm_GlobalTheory_Mem_Top_Bl_Model3_coh_expTw
-- name    : GlobalTheory.Mem.Top.Bl.Model3.coh_expTw
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T15:11:07.185491+00:00
-- url     : https://prove2.me/theorems/58771bf0-2445-597b-9f2f-b753585df76a
-- title:
--   Model3: coh exp Tw
-- statement:
--   The Model3 construction uses the coh exp Tw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/MemNonzeroPlacesOfResidueChar.lean#L230-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/MemNonzeroPlacesOfResidueChar.lean#L230-L237

import Mathlib
import Definitions.hex_f0.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonzeroPlacesOverPrimes
import Definitions.hex_26.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepColWPinned
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_ad.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemNonzeroPlacesOfResidueChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.Top.Bl.Model3
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top.GroupRetwisting NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {K : Ctx} {B : Base} {f : Fr B.toPre} {T : TwDat B} {w : ColW B f T} {Z : w.Lt} {Wt : Set B.places.Pl} {p0 : BaseLevelRowSide (w.D Z)}

theorem GlobalTheory.Mem.Top.Bl.Model3.coh_expTw (pl : Finset ℕ) (n : ℕ) (hc) (hr : ∀ p ∈ pl, ∃ z : B.LL, IsPrimitiveRoot z (p ^ n)) : Coh B (expTw B pl n hc) := by sorry
