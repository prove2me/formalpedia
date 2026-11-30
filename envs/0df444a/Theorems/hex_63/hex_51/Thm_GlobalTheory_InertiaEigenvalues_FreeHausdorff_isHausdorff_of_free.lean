-- Prove2me | Theorems.hex_63.hex_51.Thm_GlobalTheory_InertiaEigenvalues_FreeHausdorff_isHausdorff_of_free
-- name    : GlobalTheory.InertiaEigenvalues.FreeHausdorff.isHausdorff_of_free
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:29:52.752312+00:00
-- url     : https://prove2.me/theorems/635163cf-e58a-4c55-b1ec-e0d5ac527427
-- title:
--   Free Hausdorff: is Hausdorff of free
-- statement:
--   The Free Hausdorff construction uses the is Hausdorff of free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsHausdorffInvariantsQuotientOfFiniteFree.lean#L33-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsHausdorffInvariantsQuotientOfFiniteFree.lean#L33-L48

import Mathlib
import Definitions.hex_93.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImagePolynomialAction
import Definitions.hex_90.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsHausdorffInvariantsQuotientOfFiniteFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.InertiaEigenvalues GlobalTheory.InertiaEigenvalues.FreeHausdorff
open PowerSeries GlobalTheory.BK

theorem GlobalTheory.InertiaEigenvalues.FreeHausdorff.isHausdorff_of_free {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Free R M] (I : Ideal R) [h : IsHausdorff I R] : IsHausdorff I M := by sorry
