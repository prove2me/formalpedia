-- Prove2me | Theorems.hex_b9.hex_d7.Thm_PositivityTheory_Rg_Sw_Glob_GenFinLocAH_schur
-- name    : PositivityTheory.Rg.Sw.Glob.GenFinLocAH.schur
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:34:17.40858+00:00
-- url     : https://prove2.me/theorems/b9d751ab-4231-51ae-ac01-4a6e99683c58
-- title:
--   Gen Fin Loc AH: schur
-- statement:
--   The Gen Fin Loc AH construction uses the schur property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/GenFinLocD.lean#L29-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/GenFinLocD.lean#L29-L36

import Definitions.hex_42.hex_46.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GenFinLocC
import Definitions.hex_de.hex_26.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GenFinLocD
import Theorems.hex_17.hex_20.Thm_GlobalTheory_ThetaSchur_schur

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.style.haveILetI false
open Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.GenFinLocAH
variable {R : Type} [CommRing R] {n : ℕ}

theorem PositivityTheory.Rg.Sw.Glob.GenFinLocAH.schur {K : Type} [CommRing K] (P Q A B C D : Matrix (Fin n) (Fin n) K) (h1 : P * A - Q * C = 1) (h2 : P * B = Q * D)
    (hD : IsUnit D.det) : IsUnit P.det := by sorry
