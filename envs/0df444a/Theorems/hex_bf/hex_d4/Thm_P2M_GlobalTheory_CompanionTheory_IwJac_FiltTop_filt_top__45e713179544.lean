-- Prove2me | Theorems.hex_bf.hex_d4.Thm_P2M_GlobalTheory_CompanionTheory_IwJac_FiltTop_filt_top__45e713179544
-- name    : P2M_GlobalTheory_CompanionTheory_IwJac_FiltTop_filt_top__45e713179544
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:38:31.009593+00:00
-- url     : https://prove2.me/theorems/bfd442d0-9b20-537f-8fcc-c1c5ade260e1
-- title:
--   P2 M Global Theory Companion Theory Iw Jac Filt Top filt top  45e713179544: P2 M Global Theory Companion Theory Iw Jac Filt Top filt top  45e713179544
-- statement:
--   The P2 M Global Theory Companion Theory Iw Jac Filt Top filt top  45e713179544 construction uses the P2 M Global Theory Companion Theory Iw Jac Filt Top filt top  45e713179544 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiltrationEqConjNilpotentIntegral.lean#L124-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiltrationEqConjNilpotentIntegral.lean#L124-L127

import Definitions.hex_94.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiagPairs
import Definitions.hex_6f.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationEqConjNilpotentIntegral
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_18.hex_76.Thm_P2M_GlobalTheory_UnitaryHeckeBaseChange_Comparison__conj_19ccfbdd0c08

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix ValuativeRel GlobalTheory.CompanionTheory.IwJac
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwJac GlobalTheory.CompanionTheory.IwJac.FiltTop
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_IwJac_FiltTop_filt_top__45e713179544 : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (n : ℕ) (ϖ : kˣ), ord k ϖ = 1 → ∀ x : Fin n → ℤ, StrictAnti x →
      filt ϖ x n = (nO k n).map (MulAut.conj (tor ϖ x)).toMonoidHom := by sorry

alias «GlobalTheory».«CompanionTheory».«IwJac».«FiltTop».«filt_top'» := P2M_GlobalTheory_CompanionTheory_IwJac_FiltTop_filt_top__45e713179544
