-- Prove2me | Theorems.hex_a0.hex_1a.Thm_PositivityTheory_Rg_Sw_LC_CoreBb_pderiv_commute
-- name    : PositivityTheory.Rg.Sw.LC.CoreBb.pderiv_commute
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T08:55:47.739696+00:00
-- url     : https://prove2.me/theorems/a01a8dc6-96da-46c9-a19c-459636a910f0
-- title:
--   Core Bb: pderiv commute
-- statement:
--   The Core Bb construction uses the pderiv commute property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/PolynomialDerivatives/ProdMapPowSingle.lean#L57-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/PolynomialDerivatives/ProdMapPowSingle.lean#L57-L59

import Definitions.hex_0f.hex_ac.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_PolynomialDerivatives_CoreSt
import Definitions.hex_d9.hex_fb.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_PolynomialDerivatives_ProdMapPowSingle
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
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LC PositivityTheory.Rg.Sw.LC.CoreBb
open PositivityTheory.Rg.Sw
variable {m n : ℕ}

theorem PositivityTheory.Rg.Sw.LC.CoreBb.pderiv_commute (i j : Fin m × Fin n × Bool) :
    Commute ((pderiv (R := ℂ) i).toLinearMap : Module.End ℂ (PX m n)) (pderiv (R := ℂ) j).toLinearMap := by sorry
