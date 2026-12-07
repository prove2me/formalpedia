-- Prove2me | Theorems.hex_b0.hex_18.Thm_P2M_PositivityTheory_Rg_Sw_Glob_DBoundH_entD_toBlocks___94d427882cd3
-- name    : P2M_PositivityTheory_Rg_Sw_Glob_DBoundH_entD_toBlocks___94d427882cd3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:29:42.124788+00:00
-- url     : https://prove2.me/theorems/b0181ba3-6086-54a5-85dc-ea4cbc4859e4
-- title:
--   P2 M Positivity Theory Rg Sw Glob DBound H ent D to Blocks   94d427882cd3: P2 M Positivity Theory Rg Sw Glob DBound H ent D to Blocks   94d427882cd3
-- statement:
--   The P2 M Positivity Theory Rg Sw Glob DBound H ent D to Blocks   94d427882cd3 construction uses the P2 M Positivity Theory Rg Sw Glob DBound H ent D to Blocks   94d427882cd3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DBound.lean#L83-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DBound.lean#L83-L85

import Definitions.hex_ce.hex_cb.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DetNeOfPosDef
import Definitions.hex_e9.hex_8e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DBound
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
open Matrix Topology
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob
open PositivityTheory.Rg.Sw.Glob.DBoundH
variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem P2M_PositivityTheory_Rg_Sw_Glob_DBoundH_entD_toBlocks___94d427882cd3 {S : Set ℂ} {f : ℂ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ}
    (hf : EntD S f) : EntD S (fun z => (f z).toBlocks₂₂) := by sorry

alias «PositivityTheory».«Rg».«Sw».«Glob».«DBoundH».«entD_toBlocks₂₂» := P2M_PositivityTheory_Rg_Sw_Glob_DBoundH_entD_toBlocks___94d427882cd3
