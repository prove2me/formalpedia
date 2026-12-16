-- Prove2me | Theorems.hex_72.hex_ba.Thm_GlobalTheory_PolFan_CarDim_projective_quot_orad
-- name    : GlobalTheory.PolFan.CarDim.projective_quot_orad
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:01:06.226061+00:00
-- url     : https://prove2.me/theorems/72babf86-fe5a-5a29-92d8-61e2d03149ad
-- title:
--   Car Dim: projective quot orad
-- statement:
--   The Car Dim construction uses the projective quot orad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CellOfQuotientCellRadicalPullback.lean#L11-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CellOfQuotientCellRadicalPullback.lean#L11-L39

import Mathlib
import Definitions.hex_d2.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullLinInjective
import Definitions.hex_e4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdCone
import Definitions.hex_07.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellOfQuotientCellRadicalPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolFan.CarDim
noncomputable section
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.CarDim

theorem GlobalTheory.PolFan.CarDim.projective_quot_orad (E : Type) [Field E] [NumberField E] (X : Type) [AddCommGroup X] [Module (𝓞 E) X]
    [Module.Finite (𝓞 E) X] (β : LinearMap.BilinForm ℤ X) :
    Module.Projective (𝓞 E) (X ⧸ (orad β : Submodule (𝓞 E) X)) := by sorry
