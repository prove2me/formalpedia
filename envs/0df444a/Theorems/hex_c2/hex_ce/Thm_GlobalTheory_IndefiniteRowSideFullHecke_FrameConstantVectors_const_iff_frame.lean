-- Prove2me | Theorems.hex_c2.hex_ce.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FrameConstantVectors_const_iff_frame
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.FrameConstantVectors.const_iff_frame
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:09:52.499516+00:00
-- url     : https://prove2.me/theorems/c2ce5767-7ac3-578a-aff8-eadacbca810d
-- title:
--   Frame Constant Vectors: const iff frame
-- statement:
--   The Frame Constant Vectors construction uses the const iff frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/FrameConstantTwistFactor.lean#L49-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/FrameConstantTwistFactor.lean#L49-L60

import Mathlib
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_57.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPins
import Definitions.hex_40.hex_50.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FrameConstantTwistFactor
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
open NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.FrameConstantVectors
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Datum
  Formalism.IndefR.FWT Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff)
open ReciprocityTheory.ChartRestriction.G.FD (Frame)
variable {D : D7} {S T : HSp D}

theorem GlobalTheory.IndefiniteRowSideFullHecke.FrameConstantVectors.const_iff_frame (om om' : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)) {vac : WO S T → ℂ} (hv : vac ≠ 0)
    (g : GA D T) (z a : ℂ) :
    (∀ th c, IsFrameConst om vac g th c → IsFrameConst om' vac g th (z * c * a)) ↔
      frameVec om' vac g = (z * a) • frameVec om vac g := by sorry
