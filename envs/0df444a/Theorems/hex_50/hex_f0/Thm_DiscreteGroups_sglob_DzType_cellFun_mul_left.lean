-- Prove2me | Theorems.hex_50.hex_f0.Thm_DiscreteGroups_sglob_DzType_cellFun_mul_left
-- name    : DiscreteGroups.sglob.DzType.cellFun_mul_left
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:43:53.384147+00:00
-- url     : https://prove2.me/theorems/50f0c1b3-a65d-5f17-9286-c418723266b2
-- title:
--   Dz Type: cell Fun mul left
-- statement:
--   The Dz Type construction uses the cell Fun mul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/InCellMulRightIff.lean#L37-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/InCellMulRightIff.lean#L37-L45

import Mathlib
import Definitions.hex_1b.hex_f7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenVec
import Definitions.hex_68.hex_e3.Def_Development_DiscreteGroups_GlobalIrreducibility_InCellMulRightIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.SplitWeil ValuativeRel Matrix
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {m : ℕ}
  {S : Subgroup (GL (Fin m) k)}
variable (hS4 : ∀ y ∈ S, ∀ a, valuation k (((y : GL (Fin m) k) : Matrix (Fin m) (Fin m) k) a a) = 1)
include hS4

theorem DiscreteGroups.sglob.DzType.cellFun_mul_left (p₀ : parab k (eOne m)) (g : GL (Fin m) k) :
    cellFun S ((p₀ : GL (Fin m) k) * g) = dl p₀ * cellFun S g := by sorry
