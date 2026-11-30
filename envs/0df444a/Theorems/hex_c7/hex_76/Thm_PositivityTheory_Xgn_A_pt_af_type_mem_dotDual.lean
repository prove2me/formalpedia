-- Prove2me | Theorems.hex_c7.hex_76.Thm_PositivityTheory_Xgn_A_pt_af_type_mem_dotDual
-- name    : PositivityTheory.Xgn.A_pt_af_type.mem_dotDual
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:57:30.667956+00:00
-- url     : https://prove2.me/theorems/c77610fa-8fe2-55f4-a2b2-94762c775d54
-- title:
--   A pt af type: mem dot Dual
-- statement:
--   The A pt af type construction uses the mem dot Dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/XPtAfType.lean#L59-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/XPtAfType.lean#L59-L62

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_68.hex_d6.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XPtAfType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.GR ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_pt_af_type
variable {o C : Type} [CommRing o] [Field C] [Algebra o C]

theorem PositivityTheory.Xgn.A_pt_af_type.mem_dotDual (RC : Subalgebra o C) {m : ℕ} (L : AddSubgroup (Fin m → C)) (u : Fin m → C) :
    u ∈ dotDual RC L ↔ ∀ l ∈ L, l ⬝ᵥ u ∈ RC := by sorry
