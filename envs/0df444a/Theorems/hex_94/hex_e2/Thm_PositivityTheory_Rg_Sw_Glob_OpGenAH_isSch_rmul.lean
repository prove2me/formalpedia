-- Prove2me | Theorems.hex_94.hex_e2.Thm_PositivityTheory_Rg_Sw_Glob_OpGenAH_isSch_rmul
-- name    : PositivityTheory.Rg.Sw.Glob.OpGenAH.isSch_rmul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T17:39:16.229347+00:00
-- url     : https://prove2.me/theorems/94e277cf-ccf6-589e-afca-133946c7fdb7
-- title:
--   Op Gen AH: is Sch rmul
-- statement:
--   The Op Gen AH construction uses the is Sch rmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/OpGenA.lean#L43-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/OpGenA.lean#L43-L46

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

theorem PositivityTheory.Rg.Sw.Glob.OpGenAH.isSch_rmul (a : Matrix (Fin n) (Fin n) ℂ) (ha : IsUnit a.det) {f : EE → ℂ} (hf : IsSch f) :
    IsSch (fun u => f (Matrix.of u * a)) := by sorry
