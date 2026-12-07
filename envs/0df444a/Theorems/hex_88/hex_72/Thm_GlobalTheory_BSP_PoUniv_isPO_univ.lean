-- Prove2me | Theorems.hex_88.hex_72.Thm_GlobalTheory_BSP_PoUniv_isPO_univ
-- name    : GlobalTheory.BSP.PoUniv.isPO_univ
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:38:57.19175+00:00
-- url     : https://prove2.me/theorems/8872700c-c4e8-5df1-a78d-8d63198517fc
-- title:
--   Po Univ: is PO univ
-- statement:
--   The Po Univ construction uses the is PO univ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PrismPushoutModAdicPowUniversal.lean#L107-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PrismPushoutModAdicPowUniversal.lean#L107-L234

import Mathlib
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdIPowLe
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_c2.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrismHomMapIdealEqStatement
import Definitions.hex_53.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeltaAddSubMemPow
import Definitions.hex_4d.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsStablePrismHomComp
import Definitions.hex_68.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrismPushoutModAdicPowUniversal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Prism GlobalTheory.BSP CategoryTheory
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.PoUniv
variable {l : ℕ} {R : Type} [CommRing R]
open CategoryTheory

theorem GlobalTheory.BSP.PoUniv.isPO_univ (l : ℕ) [Fact l.Prime] (R : Type) [CommRing R]
    (B C B' C' : _root_.GlobalTheory.Prism.Obj l R) (h : _root_.GlobalTheory.Prism.Hom B C)
    (k : _root_.GlobalTheory.Prism.Hom B B') (k' : _root_.GlobalTheory.Prism.Hom C C') (h' : _root_.GlobalTheory.Prism.Hom B' C')
    (H : _root_.GlobalTheory.BSP.IsPO h k k' h') (Q : _root_.GlobalTheory.Prism.Obj l R)
    (a : _root_.GlobalTheory.Prism.Hom C Q) (b : _root_.GlobalTheory.Prism.Hom B' Q)
    (hab : a.comp h = b.comp k) :
    ∃! c : _root_.GlobalTheory.Prism.Hom C' Q,
      c.comp k' = a ∧ c.comp h' = b := by sorry
