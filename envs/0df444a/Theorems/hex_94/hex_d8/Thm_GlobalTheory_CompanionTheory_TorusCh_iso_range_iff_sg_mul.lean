-- Prove2me | Theorems.hex_94.hex_d8.Thm_GlobalTheory_CompanionTheory_TorusCh_iso_range_iff_sg_mul
-- name    : GlobalTheory.CompanionTheory.TorusCh.iso_range_iff_sg_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:26:30.503133+00:00
-- url     : https://prove2.me/theorems/94d8cfc3-a12b-5f45-b076-f2b686e1b28b
-- title:
--   Torus Ch: iso range iff sg mul
-- statement:
--   The Torus Ch construction uses the iso range iff sg mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RangeIsotropicIffInvolutionMulZero.lean#L19-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RangeIsotropicIffInvolutionMulZero.lean#L19-L59

import Mathlib
import Definitions.hex_46.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulEqOfRangeLe
import Definitions.hex_24.hex_86.Def_GroundTheory_AutomorphicForms_AnisotropicHeight
import Definitions.hex_0d.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RangeIsotropicIffInvolutionMulZero
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4 GlobalTheory.CompanionTheory.TorusCh
open scoped Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TorusCh

theorem GlobalTheory.CompanionTheory.TorusCh.iso_range_iff_sg_mul (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ)
    (d : GL (Fin n) E) (π : Matrix (Fin n) (Fin n) E) :
    LinearMap.range (Matrix.toLin' π) ≤ perpD (conjE E) d (LinearMap.range (Matrix.toLin' π)) ↔
      sg d π * π = 0 := by sorry
