-- Prove2me | Theorems.hex_69.hex_c4.Thm_GlobalTheory_PointwiseBound_uInv_eq_zero
-- name    : GlobalTheory.PointwiseBound.uInv_eq_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T20:47:27.116581+00:00
-- url     : https://prove2.me/theorems/69c4fcce-a8f3-5df3-9276-0805673f1d9d
-- title:
--   Pointwise Bound: u Inv eq zero
-- statement:
--   The Pointwise Bound construction uses the u Inv eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/WaveIsometryOfRadial.lean#L20-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/WaveIsometryOfRadial.lean#L20-L32

import Mathlib
import Definitions.hex_1d.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MemLevelZeroOfMemGroup
import Definitions.hex_2d.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsNormBoundThreeFamilies
import Definitions.hex_d4.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutDec
import Definitions.hex_d9.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_BesselIntegrals_BesselXiIntegrable
import Definitions.hex_47.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsometryOfBounded
import Definitions.hex_70.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PictureMemStableBounded
import Definitions.hex_f8.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PlaneWaveBoundOfCompactPositivity
import Definitions.hex_a0.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LiftBoundOfCompactPositivity
import Definitions.hex_30.hex_70.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PosAtOfCptCoefOfThmPActualCpt
import Definitions.hex_d8.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WaveIsometryOfRadial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PointwiseBound
noncomputable section
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.QuantumDeterminants

theorem GlobalTheory.PointwiseBound.uInv_eq_zero {Y Z : Type} [AddCommGroup Z] [Module ℂ Z] (s : ℂ) (g : Y) :
    ∀ (w : List C.Letter) (x : Wd.Ix (Fin w.length) → Y → Z) (e : Wd.Ix (Fin w.length)),
      (∀ a, x a g = 0) → KB.uInv s w x e g = 0
  := by sorry
