-- Prove2me | Theorems.hex_56.hex_31.Thm_PositivityTheory_Rg_Sw_Glob_SchDH_hasDerivAt_curve
-- name    : PositivityTheory.Rg.Sw.Glob.SchDH.hasDerivAt_curve
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:43:38.603088+00:00
-- url     : https://prove2.me/theorems/5631b7c6-5580-51fa-a770-5394289dc84e
-- title:
--   Sch DH: has Deriv At curve
-- statement:
--   The Sch DH construction uses the has Deriv At curve property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DerivationOfQuadraticForm.lean#L90-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DerivationOfQuadraticForm.lean#L90-L125

import Definitions.hex_07.hex_09.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_MatLApply
import Definitions.hex_f1.hex_80.Def_GroundTheory_GlobalFields_CompletionAtPlace
import Definitions.hex_f7.hex_ce.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DerivationOfQuadraticForm
import Theorems.hex_26.hex_54.Thm_GlobalTheory_CuspRep_hasDerivAt_curve

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology MvPolynomial
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.SchDH
variable {m n : ℕ}

theorem PositivityTheory.Rg.Sw.Glob.SchDH.hasDerivAt_curve (c : ℝ) (X : Matrix (Fin m) (Fin m) ℂ) (P : PX m n) (x : Fin m → Fin n → ℂ) :
    HasDerivAt (fun t : ℝ => fP c P (matL (NormedSpace.exp ((t : ℂ) • X)) x)) (fP c (vfX c X P) x) 0 := by sorry
