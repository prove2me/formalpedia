-- Prove2me | Theorems.hex_59.hex_c2.Thm_GlobalTheory_BSP_CoordEx_equivFun_eq
-- name    : GlobalTheory.BSP.CoordEx.equivFun_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T10:13:59.793832+00:00
-- url     : https://prove2.me/theorems/59c28819-00c7-5b49-9fcf-11724ff52a43
-- title:
--   Coord Ex: equiv Fun eq
-- statement:
--   The Coord Ex construction uses the equiv Fun eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FramedFCrystalExistsCoordsEveryPrism.lean#L40-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FramedFCrystalExistsCoordsEveryPrism.lean#L40-L42

import Mathlib
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdIPowLe
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_75.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FramedFCrystalExistsCoordsEveryPrism
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.CoordEx

theorem GlobalTheory.BSP.CoordEx.equivFun_eq {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] {d : ℕ}
    (b : Module.Basis (Fin d) A M) (y : M) (c : Fin d → A) (h : y = ∑ i, c i • b i) : b.equivFun y = c := by sorry
