-- Prove2me | Theorems.hex_49.hex_82.Thm_GlobalTheory_degrees_eq_image_pairs
-- name    : GlobalTheory.degrees_eq_image_pairs
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T23:44:36.500869+00:00
-- url     : https://prove2.me/theorems/49821e1b-d795-4856-98e7-c0eacd460ff5
-- title:
--   Global Theory: degrees eq image pairs
-- statement:
--   The Global Theory construction uses the degrees eq image pairs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LagrangePrimePowMemIsotypicDegreePolySpan.lean#L12-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LagrangePrimePowMemIsotypicDegreePolySpan.lean#L12-L21

import Mathlib
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImageStableDegreeBounds
import Definitions.hex_8c.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_RepresentationBounds
import Definitions.hex_1e.hex_f6.Def_Formalism_PadicSubsetSums_StableGradedCounts_ARCReuse
import Definitions.hex_9c.hex_6a.Def_Formalism_PadicSubsetSums_StableGradedCounts_LagrangeBound
import Definitions.hex_48.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LagrangePrimePowMemIsotypicDegreePolySpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK
open GlobalTheory
open GlobalTheory.IndefiniteRowSideFullHecke.ImageStableDegreeBounds

theorem GlobalTheory.degrees_eq_image_pairs {e : ℕ} (Sig : Finset (ZMod e)) (c : ZMod e) (m m' : ℕ) :
    degrees Sig c m m' =
      ((Sig.image fun s => (c - s).val) ×ˢ Finset.Ico m m').image (fun p : ℕ × ℕ => p.1 + p.2 * e) := by sorry
