-- Prove2me | Theorems.hex_5a.hex_9a.Thm_UpperTheory_V_Z_Sym_Glob_box_relIndex
-- name    : UpperTheory.V.Z.Sym.Glob.box_relIndex
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:10:01.755445+00:00
-- url     : https://prove2.me/theorems/5a9aa657-ca02-53ef-b716-4b8b662b1d43
-- title:
--   Glob: box rel Index
-- statement:
--   The Glob construction uses the box rel Index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GlobalUnitaryForms/IntegralStabilizers/FinKAbs.lean#L334-L361
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GlobalUnitaryForms/IntegralStabilizers/FinKAbs.lean#L334-L361

import Definitions.hex_5b.hex_1c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_IsGenEig
import Definitions.hex_79.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinKAbs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Glob

theorem UpperTheory.V.Z.Sym.Glob.box_relIndex {I G : Type} [Group G] {Gv : I → Type} [∀ v, Group (Gv v)] {K : ∀ v, Subgroup (Gv v)} (P : RPG G Gv K)
    (U U' : ∀ v, Subgroup (Gv v)) (S : Finset I) (h1 : ∀ v ∈ S, (U' v).relIndex (U v) ≠ 0) (h2 : ∀ v ∉ S, U v ≤ U' v) :
    (P.box U').relIndex (P.box U) ≠ 0 := by sorry
