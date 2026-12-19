-- Prove2me | Theorems.hex_99.hex_8d.Thm_GlobalTheory_Fam_xi_chrEq_cols
-- name    : GlobalTheory.Fam.xi_chrEq_cols
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:02:37.277048+00:00
-- url     : https://prove2.me/theorems/998dcb30-523f-5617-9e6b-71030a3031ee
-- title:
--   Fam: xi chr Eq cols
-- statement:
--   The Fam construction uses the xi chr Eq cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TwistCharacterMatchesWitness.lean#L14-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TwistCharacterMatchesWitness.lean#L14-L36

import Mathlib
import Definitions.hex_a7.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PtRows
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BrgStdR
import Definitions.hex_57.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsScaleWithBoundedGamma
import Definitions.hex_85.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedArgsColumnHeq
import Definitions.hex_79.hex_84.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_IsLinked
import Definitions.hex_f0.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TwistCharacterMatchesWitness
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Fc GlobalTheory.MiS GlobalTheory.Fam
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 Formalism.IndefR Formalism.IndefR.Links
open GlobalTheory GlobalTheory.Fam
set_option maxHeartbeats 1000000

theorem GlobalTheory.Fam.xi_chrEq_cols : ∀ {hL : GlobalTheory.Published.LocalLanglandsGL} {p : Bl.Prm hL} {K : Ctx} (q : Bl.WPt p.s K) {c : ℝ} (b : Bundle (q.w.D q.Z) q.O c), Bl.BWit q b → ∀ t, Formalism.IndefR.Links.ChrEq ((pk (packB b)).xi t) (q.w.I.xi (b.P.I.tup t)) := by sorry
