-- Prove2me | Theorems.hex_be.hex_69.Thm_PositivityTheory_Rg_Sw_Glob_RhoH_fP_inj
-- name    : PositivityTheory.Rg.Sw.Glob.RhoH.fP_inj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:58:49.624697+00:00
-- url     : https://prove2.me/theorems/be6994fc-7a41-5756-8587-eb8b8c80523c
-- title:
--   Rho H: f P inj
-- statement:
--   The Rho H construction uses the f P inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/LocRhoF.lean#L58-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/LocRhoF.lean#L58-L67

import Definitions.hex_00.hex_eb.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_FourierZeroN
import Definitions.hex_08.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryGroupFamilyZariskiDense
import Definitions.hex_d8.hex_ba.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocRhoF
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

theorem PositivityTheory.Rg.Sw.Glob.RhoH.fP_inj {m : ℕ} (c : ℝ) {P Q : PX m n} (h : fP c P = fP c Q) : P = Q := by sorry
