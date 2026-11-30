-- Prove2me | Theorems.hex_db.hex_42.Thm_P2M_GlobalTheory_LeviIso_MapRadial_hs_nonneg__d7722a3c91d2
-- name    : P2M_GlobalTheory_LeviIso_MapRadial_hs_nonneg__d7722a3c91d2
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:11:37.373802+00:00
-- url     : https://prove2.me/theorems/db4220a5-81cb-5018-a378-6b61e964eb4f
-- title:
--   P2 M Global Theory Levi Iso Map Radial hs nonneg  d7722a3c91d2: P2 M Global Theory Levi Iso Map Radial hs nonneg  d7722a3c91d2
-- statement:
--   The P2 M Global Theory Levi Iso Map Radial hs nonneg  d7722a3c91d2 construction uses the P2 M Global Theory Levi Iso Map Radial hs nonneg  d7722a3c91d2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsRadialMapUnitaryLeviBlockProduct.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsRadialMapUnitaryLeviBlockProduct.lean#L18-L20

import Mathlib
import Definitions.hex_02.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SigmaFiniteOfRealSmul
import Definitions.hex_4b.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RiemannianHaarGaugeWholeGroup
import Definitions.hex_fe.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarComplexGLMatricesConjAndSingularNull
import Definitions.hex_71.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HilbertSchmidtEqReTrace
import Definitions.hex_b0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasEuclideanBallVolumeSublevelAsymptoticsProdStatement
import Definitions.hex_51.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasEuclideanBallVolumeHaarComplexGLInverseStatement
import Definitions.hex_76.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EuclideanBallAsymptoticsFinitePiStatement
import Definitions.hex_d2.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsRadialMapUnitaryLeviBlockProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.LeviIso
open GlobalTheory GlobalTheory.LeviIso GlobalTheory.LeviIso.MapRadial

theorem P2M_GlobalTheory_LeviIso_MapRadial_hs_nonneg__d7722a3c91d2 {n : ℕ} (g : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ Formalism.REAL.hs g := by sorry

alias «GlobalTheory».«LeviIso».«MapRadial».«hs_nonneg'» := P2M_GlobalTheory_LeviIso_MapRadial_hs_nonneg__d7722a3c91d2
