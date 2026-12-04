-- Prove2me | Theorems.hex_d3.hex_f6.Thm_GlobalTheory_CompanionTheory_IwJac_FiltTop_conj_tor_apply
-- name    : GlobalTheory.CompanionTheory.IwJac.FiltTop.conj_tor_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T15:31:17.911274+00:00
-- url     : https://prove2.me/theorems/d3f66b41-30a2-5df8-9525-19841ba5dddc
-- title:
--   Filt Top: conj tor apply
-- statement:
--   The Filt Top construction uses the conj tor apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiltrationEqConjNilpotentIntegral.lean#L22-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiltrationEqConjNilpotentIntegral.lean#L22-L29

import Definitions.hex_94.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiagPairs
import Definitions.hex_6f.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationEqConjNilpotentIntegral
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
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

theorem GlobalTheory.CompanionTheory.IwJac.FiltTop.conj_tor_apply (ϖ : kˣ) (y : Fin n → ℤ) (m : GL (Fin n) k) (i j : Fin n) :
    ((MulAut.conj (tor ϖ y) m : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) i j =
      ((ϖ ^ (y i - y j) : kˣ) : k) * (m : Matrix (Fin n) (Fin n) k) i j := by sorry
