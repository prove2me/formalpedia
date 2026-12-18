-- Prove2me | Theorems.hex_ca.hex_f1.Thm_GlobalTheory_GSep_IntLabel_zmod_tors
-- name    : GlobalTheory.GSep.IntLabel.zmod_tors
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T02:35:45.062771+00:00
-- url     : https://prove2.me/theorems/caf1f38e-dc41-5882-bb26-7531a7c08a21
-- title:
--   Int Label: zmod tors
-- statement:
--   The Int Label construction uses the zmod tors property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemDividingLabelsIffClassZero.lean#L103-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemDividingLabelsIffClassZero.lean#L103-L121

import Mathlib
import Definitions.hex_31.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTraitsOnOfHasTraitsP
import Definitions.hex_61.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsActIffIsDiagEnd
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_1f.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLabelsSurjectiveHomLatticeModLevelStatement
import Definitions.hex_3f.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionTranslateOfClassZeroDividingStatement
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMemberDividingLabelClassZeroStatement
import Definitions.hex_99.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDividingLabelsIffClassZero
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory GlobalTheory.GSep GlobalTheory.GSep.IntLabel
variable {G X : Type} [AddCommGroup G] [AddCommGroup X] {N : ℕ} {Y : G → X → Prop}

theorem GlobalTheory.GSep.IntLabel.zmod_tors {p J M : ℕ} (hp : 0 < p) (hJ : 1 ≤ J) (hM : M = p ^ J) (x : ZMod M) (hx : p • x = 0) :
    ∃ y : ZMod M, x = p ^ (J - 1) • y := by sorry
