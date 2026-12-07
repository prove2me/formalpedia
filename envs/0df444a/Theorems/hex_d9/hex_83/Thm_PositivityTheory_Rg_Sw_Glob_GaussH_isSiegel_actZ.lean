-- Prove2me | Theorems.hex_d9.hex_83.Thm_PositivityTheory_Rg_Sw_Glob_GaussH_isSiegel_actZ
-- name    : PositivityTheory.Rg.Sw.Glob.GaussH.isSiegel_actZ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:45:45.841616+00:00
-- url     : https://prove2.me/theorems/d9836c7e-ca19-5ca9-8401-adb04b766b2f
-- title:
--   Gauss H: is Siegel act Z
-- statement:
--   The Gauss H construction uses the is Siegel act Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/GaussE.lean#L34-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/GaussE.lean#L34-L56

import Definitions.hex_cf.hex_10.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GaussD
import Definitions.hex_da.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GaussE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix ComplexOrder
open Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.GaussH
variable {n : ℕ}

theorem PositivityTheory.Rg.Sw.Glob.GaussH.isSiegel_actZ (y : GR n) {Z : Matrix (Fin n) (Fin n) ℂ} (hZ : IsSiegel Z) : IsSiegel (actZ y Z) := by sorry
