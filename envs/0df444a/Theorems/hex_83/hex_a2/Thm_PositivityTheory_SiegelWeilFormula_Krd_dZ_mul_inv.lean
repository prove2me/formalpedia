-- Prove2me | Theorems.hex_83.hex_a2.Thm_PositivityTheory_SiegelWeilFormula_Krd_dZ_mul_inv
-- name    : PositivityTheory.SiegelWeilFormula.Krd.dZ_mul_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:08:16.516166+00:00
-- url     : https://prove2.me/theorems/83a2539b-3ed1-5f5b-95aa-6a52c1fc647f
-- title:
--   Krd: d Z mul inv
-- statement:
--   The Krd construction uses the d Z mul inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/CayleyTransform/DZTranspose.lean#L39-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/CayleyTransform/DZTranspose.lean#L39-L40

import Definitions.hex_7d.hex_42.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AuxiliaryPrimeFunction
import Definitions.hex_8c.hex_4a.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_DZTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Krd
variable {n : ℕ}

theorem PositivityTheory.SiegelWeilFormula.Krd.dZ_mul_inv {ζ : ℂ} (h : ζ ≠ 0) : dZ n ζ * dZ n ζ⁻¹ = 1 := by sorry
