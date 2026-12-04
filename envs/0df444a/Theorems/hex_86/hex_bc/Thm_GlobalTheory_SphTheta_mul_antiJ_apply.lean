-- Prove2me | Theorems.hex_86.hex_bc.Thm_GlobalTheory_SphTheta_mul_antiJ_apply
-- name    : GlobalTheory.SphTheta.mul_antiJ_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T16:16:50.143984+00:00
-- url     : https://prove2.me/theorems/86bc7fde-af0e-524a-b7c5-accd4d5474da
-- title:
--   Sph Theta: mul anti J apply
-- statement:
--   The Sph Theta construction uses the mul anti J apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsPairingSingleNe.lean#L83-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsPairingSingleNe.lean#L83-L85

import Mathlib
import Definitions.hex_ad.hex_b9.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SphericalThetaInertPlace
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_2f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsHeisTrivial
import Definitions.hex_18.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryGl1UnitValuation
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPairingSingleNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SphTheta
open Matrix Formalism.UG GlobalTheory.Hk3 GlobalTheory.FinWeil
variable {L : Type} [Field L]
variable [Valued L (WithZero (Multiplicative ℤ))]
variable {M : Type} [AddCommGroup M] [Module ℂ M]
omit [Valued L (WithZero (Multiplicative ℤ))]

theorem GlobalTheory.SphTheta.mul_antiJ_apply {n : ℕ} {β : Type} (A : Matrix β (Fin n) L) (i : β) (j : Fin n) : (A * antiJ L n) i j = A i j.rev := by sorry
