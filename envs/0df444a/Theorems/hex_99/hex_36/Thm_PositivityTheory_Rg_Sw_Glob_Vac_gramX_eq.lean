-- Prove2me | Theorems.hex_99.hex_36.Thm_PositivityTheory_Rg_Sw_Glob_Vac_gramX_eq
-- name    : PositivityTheory.Rg.Sw.Glob.Vac.gramX_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T19:25:58.718177+00:00
-- url     : https://prove2.me/theorems/99362a22-4782-5bbc-a59d-f469609a6d0c
-- title:
--   Vac: gram X eq
-- statement:
--   The Vac construction uses the gram X eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/LocVacD.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/LocVacD.lean#L14-L18

import Definitions.hex_4c.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocVacA
import Definitions.hex_2d.hex_ef.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocVacD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped ComplexConjugate
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.Vac
variable {m n : ℕ}

theorem PositivityTheory.Rg.Sw.Glob.Vac.gramX_eq (ε : Fin m → Bool) (x : Fin m → Fin n → ℂ) (j i : Fin n) :
    gramX ε x j i = ∑ a, (sR ε a : ℂ) * (star (x a j) * x a i) := by sorry
