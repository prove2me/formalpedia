-- Prove2me | Theorems.hex_88.hex_c6.Thm_GlobalTheory_PolFan_CarDim_qEquiv_mk
-- name    : GlobalTheory.PolFan.CarDim.qEquiv_mk
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:39:29.798118+00:00
-- url     : https://prove2.me/theorems/88c68345-ce3a-5f57-bc5b-cb9cd5973470
-- title:
--   Car Dim: q Equiv mk
-- statement:
--   The Car Dim construction uses the q Equiv mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PullLinInjective.lean#L96-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PullLinInjective.lean#L96-L97

import Mathlib
import Definitions.hex_9c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBaryStageStart
import Definitions.hex_d2.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullLinInjective
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef
open GlobalTheory GlobalTheory.PolFan
open GlobalTheory.PolFan.CarDim
variable {O : Type} [CommRing O] {X X₁ : Type} [AddCommGroup X] [Module O X] [AddCommGroup X₁] [Module O X₁]

theorem GlobalTheory.PolFan.CarDim.qEquiv_mk {r : X →ₗ[O] X₁} (hr : Function.Surjective r) (N : Submodule O X₁) (x : X) :
    qEquiv hr N (Submodule.Quotient.mk x) = Submodule.Quotient.mk (r x) := by sorry
