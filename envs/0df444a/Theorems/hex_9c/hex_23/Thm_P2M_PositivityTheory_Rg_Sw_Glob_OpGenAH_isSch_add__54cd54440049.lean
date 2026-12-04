-- Prove2me | Theorems.hex_9c.hex_23.Thm_P2M_PositivityTheory_Rg_Sw_Glob_OpGenAH_isSch_add__54cd54440049
-- name    : P2M_PositivityTheory_Rg_Sw_Glob_OpGenAH_isSch_add__54cd54440049
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T17:39:08.523489+00:00
-- url     : https://prove2.me/theorems/9c23c7fd-ece1-5a15-8979-0dd25ba79dcf
-- title:
--   P2 M Positivity Theory Rg Sw Glob Op Gen AH is Sch add  54cd54440049: P2 M Positivity Theory Rg Sw Glob Op Gen AH is Sch add  54cd54440049
-- statement:
--   The P2 M Positivity Theory Rg Sw Glob Op Gen AH is Sch add  54cd54440049 construction uses the P2 M Positivity Theory Rg Sw Glob Op Gen AH is Sch add  54cd54440049 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/OpGenA.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/OpGenA.lean#L16-L19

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

theorem P2M_PositivityTheory_Rg_Sw_Glob_OpGenAH_isSch_add__54cd54440049 {f g : EE → ℂ} (hf : IsSch f) (hg : IsSch g) : IsSch (fun u => f u + g u) := by sorry

alias «PositivityTheory».«Rg».«Sw».«Glob».«OpGenAH».«isSch_add'» := P2M_PositivityTheory_Rg_Sw_Glob_OpGenAH_isSch_add__54cd54440049
