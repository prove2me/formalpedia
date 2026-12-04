-- Prove2me | Theorems.hex_a5.hex_be.Thm_GlobalTheory_CompHt_IsImageDeg_pos
-- name    : GlobalTheory.CompHt.IsImageDeg.pos
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:46:51.219565+00:00
-- url     : https://prove2.me/theorems/a5be9f5e-1e0e-5f1b-91e9-d0e87915c124
-- title:
--   Is Image Deg: pos
-- statement:
--   The Is Image Deg construction uses the pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AevalEqZeroOfMemConeIdeal.lean#L197-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AevalEqZeroOfMemConeIdeal.lean#L197-L199

import Mathlib
import Definitions.hex_52.hex_7f.Def_Formalism_DegreeFormula_FlagDegFormula
import Definitions.hex_dd.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeightIffOfDegreeEq
import Definitions.hex_e1.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IrreducibleOfIrreducibleMap
import Definitions.hex_50.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinSubstLinSubst
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos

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
open MvPolynomial NumberField Module Filter Topology GlobalTheory.ChowHt
open scoped ENNReal
variable {K V Ω : Type} [Field K] [AddCommGroup V] [Module K V] [Field Ω] [Algebra K Ω]

theorem GlobalTheory.CompHt.IsImageDeg.pos {ev : V →ₗ[K] Ω} {D δ : ℕ} (h : IsImageDeg ev D δ) : 0 < δ := by sorry
