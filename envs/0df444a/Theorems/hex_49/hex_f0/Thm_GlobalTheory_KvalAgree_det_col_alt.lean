-- Prove2me | Theorems.hex_49.hex_f0.Thm_GlobalTheory_KvalAgree_det_col_alt
-- name    : GlobalTheory.KvalAgree.det_col_alt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:20:24.896911+00:00
-- url     : https://prove2.me/theorems/49f06e1e-bb3a-5fcd-aaf3-0719c66860e9
-- title:
--   Kval Agree: det col alt
-- statement:
--   The Kval Agree construction uses the det col alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CoeffApplyDPIvOfKvalGe.lean#L64-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CoeffApplyDPIvOfKvalGe.lean#L64-L87

import Mathlib
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_9a.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsPlaceCofactorValuationLowerBound
import Definitions.hex_4f.hex_41.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ModelsOK
import Definitions.hex_47.hex_83.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Cobdry
import Definitions.hex_25.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualOm
import Definitions.hex_05.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoeffApplyDPIvOfKvalGe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.FrobeniusOrbits GlobalTheory.TwU Classical
noncomputable section
open GlobalTheory GlobalTheory.KvalAgree

theorem GlobalTheory.KvalAgree.det_col_alt {R : Type} [CommRing R] {h r : ℕ} (M : Fin h → Fin r → R) (J : Fin h → Fin r) :
    Matrix.det (Matrix.of fun i k : Fin h => M i (J k)) = 0 ∨
      ∃ (e : Fin h ↪o Fin r) (u : ℤˣ), Matrix.det (Matrix.of fun i k : Fin h => M i (J k)) =
        ((u : ℤ) : R) * Matrix.det (Matrix.of fun i k : Fin h => M i (e k)) := by sorry
