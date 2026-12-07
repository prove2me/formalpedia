-- Prove2me | Theorems.hex_52.hex_2c.Thm_PositivityTheory_Rg_Sw_Glob_GenFinLocAH_eI_mul_eI
-- name    : PositivityTheory.Rg.Sw.Glob.GenFinLocAH.eI_mul_eI
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:31:18.433597+00:00
-- url     : https://prove2.me/theorems/522c0559-5009-51d5-a5f1-9f12a88c9727
-- title:
--   Gen Fin Loc AH: e I mul e I
-- statement:
--   The Gen Fin Loc AH construction uses the e I mul e I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/GenFinLocC.lean#L33-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/GenFinLocC.lean#L33-L34

import Definitions.hex_0c.hex_ac.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GenFinLocB
import Definitions.hex_42.hex_46.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GenFinLocC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.GenFinLocAH
variable {R : Type} [CommRing R] {n : ℕ}

theorem PositivityTheory.Rg.Sw.Glob.GenFinLocAH.eI_mul_eI (I : Finset (Fin n)) : (eI I : Matrix (Fin n) (Fin n) R) * eI I = eI I := by sorry
