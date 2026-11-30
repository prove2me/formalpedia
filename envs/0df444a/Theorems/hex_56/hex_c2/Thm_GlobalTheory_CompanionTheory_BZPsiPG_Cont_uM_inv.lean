-- Prove2me | Theorems.hex_56.hex_c2.Thm_GlobalTheory_CompanionTheory_BZPsiPG_Cont_uM_inv
-- name    : GlobalTheory.CompanionTheory.BZPsiPG.Cont.uM_inv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:26:12.384308+00:00
-- url     : https://prove2.me/theorems/56c281c6-d0d1-55a1-92b6-63c7f7b38093
-- title:
--   Cont: u M inv
-- statement:
--   The Cont construction uses the u M inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousLeviUnipotentProj.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousLeviUnipotentProj.lean#L32-L35

import Mathlib
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUMOfMem
import Definitions.hex_70.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothPsiMinus
import Definitions.hex_a0.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMirProj
import Definitions.hex_e7.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousLeviUnipotentProj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.Rodier GlobalTheory.CompanionTheory.BZPsiPG
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPsiPG GlobalTheory.CompanionTheory.BZPsiPG.Cont
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.BZPsiPG.Cont.uM_inv (n : ℕ) (y : Fin n → k) : (uM k n y)⁻¹ = uM k n (-y) := by sorry
