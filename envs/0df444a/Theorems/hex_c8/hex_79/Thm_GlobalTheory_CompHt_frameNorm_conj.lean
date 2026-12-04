-- Prove2me | Theorems.hex_c8.hex_79.Thm_GlobalTheory_CompHt_frameNorm_conj
-- name    : GlobalTheory.CompHt.frameNorm_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:26:18.897493+00:00
-- url     : https://prove2.me/theorems/c87938a9-7cb6-5f9e-bf82-407bdccd993f
-- title:
--   Comp Ht: frame Norm conj
-- statement:
--   The Comp Ht construction uses the frame Norm conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsHomogeneousCompIdeal.lean#L21-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsHomogeneousCompIdeal.lean#L21-L28

import Mathlib
import Definitions.hex_7e.hex_c8.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveComp
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_b3.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_GenFrExAndGenFromTest
import Definitions.hex_23.hex_54.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EqualVolumeMeanCorrection
import Definitions.hex_e9.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHomogeneousCompIdeal
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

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
open GlobalTheory GlobalTheory.CompHt
open MvPolynomial NumberField IsDedekindDomain Module Filter GlobalTheory.ChowHt GlobalTheory.AllWt
open scoped ENNReal
variable {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V]

theorem GlobalTheory.CompHt.frameNorm_conj {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.det ≠ 0) (x : Fin N → ℂ) :
    frameNorm (A.map (starRingEnd ℂ)) (fun j => starRingEnd ℂ (x j)) = frameNorm A x := by sorry
