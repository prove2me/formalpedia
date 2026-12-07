-- Prove2me | Theorems.hex_c7.hex_f3.Thm_GlobalTheory_FrameColSmul_mulVec_mem
-- name    : GlobalTheory.FrameColSmul.mulVec_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:42:29.128642+00:00
-- url     : https://prove2.me/theorems/c7f3b1bc-4b9a-5593-ae44-3ebc5061361c
-- title:
--   Frame Col Smul: mul Vec mem
-- statement:
--   The Frame Col Smul construction uses the mul Vec mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameMulVecCompletedIdealMemCompletedIdealLattic.lean#L54-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameMulVecCompletedIdealMemCompletedIdealLattic.lean#L54-L62

import Definitions.hex_14.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrConjApply
import Definitions.hex_62.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameMulVecCompletedIdealMemCompletedIdealLattic
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_c9.hex_a2.Thm_GlobalTheory_UnitarySwap_mulVec_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.TestLat GlobalTheory.SumSize GlobalTheory.RowClaim GlobalTheory.ClassCount
open GlobalTheory.FrameTransport
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.FrameColSmul

theorem GlobalTheory.FrameColSmul.mulVec_mem : ∀ {D : D7} {n : ℕ} (fr : GL (Fin n) D.host.E) (𝔪 : Ideal (𝓞 D.host.E)) (w : Fin n → Lev.EAf D), (∀ i, w i ∈ Submodule.span (Formalism.L2.Herm.intAf D.host.F D.host.E) ((fun b : 𝓞 D.host.E => GlobalTheory.FrameTransport.inclEAf D (b : D.host.E)) '' (𝔪 : Set (𝓞 D.host.E)))) → (Formalism.UG.bc (GlobalTheory.FrameTransport.inclEAf D) fr).val *ᵥ w ∈ Formalism.L2.Herm.hatL (F := D.host.F) (𝔪 • colLat fr) := by sorry
