-- Prove2me | Theorems.hex_ca.hex_63.Thm_PositivityTheory_Rg_Sw_Glob_RhoH_gs_ne_zero
-- name    : PositivityTheory.Rg.Sw.Glob.RhoH.gs_ne_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:59:19.199949+00:00
-- url     : https://prove2.me/theorems/ca633181-4106-595b-9b8c-23f134495b1e
-- title:
--   Rho H: gs ne zero
-- statement:
--   The Rho H construction uses the gs ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/LocRhoF.lean#L56-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/LocRhoF.lean#L56-L56

import Definitions.hex_00.hex_eb.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_FourierZeroN
import Definitions.hex_08.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryGroupFamilyZariskiDense
import Definitions.hex_d8.hex_ba.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocRhoF
import Theorems.hex_f9.hex_2f.Thm_Formalism_FrobeniusOrbits_Cond_gs_ne_zero
import Theorems.hex_67.hex_97.Thm_ReciprocityTheory_ReducedBases_T2_gs_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.RhoH
variable {n : ℕ}

theorem PositivityTheory.Rg.Sw.Glob.RhoH.gs_ne_zero {m : ℕ} (c : ℝ) (u : Fin m → Fin n → ℂ) : gs c u ≠ 0 := by sorry
