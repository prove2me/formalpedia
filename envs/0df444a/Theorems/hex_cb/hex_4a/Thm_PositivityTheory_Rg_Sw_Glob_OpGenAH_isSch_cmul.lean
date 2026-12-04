-- Prove2me | Theorems.hex_cb.hex_4a.Thm_PositivityTheory_Rg_Sw_Glob_OpGenAH_isSch_cmul
-- name    : PositivityTheory.Rg.Sw.Glob.OpGenAH.isSch_cmul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T17:38:50.081093+00:00
-- url     : https://prove2.me/theorems/cb4a743f-baa0-508c-9462-e7bc57a9640d
-- title:
--   Op Gen AH: is Sch cmul
-- statement:
--   The Op Gen AH construction uses the is Sch cmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/OpGenA.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/OpGenA.lean#L21-L23

import Definitions.hex_e3.hex_d0.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_OpGenSt
import Definitions.hex_c1.hex_e7.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_OpGenA
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix ContDiff
open MvPolynomial
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.OpGenAH
variable {m n : ℕ}
local notation "EE" => (Fin m → Fin n → ℂ)

theorem PositivityTheory.Rg.Sw.Glob.OpGenAH.isSch_cmul (c : ℂ) {f : EE → ℂ} (hf : IsSch f) : IsSch (fun u => c * f u) := by sorry
