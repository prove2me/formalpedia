-- Prove2me | Theorems.hex_89.hex_69.Thm_DiscreteGroups_sglob_DzType_cellFun_wRev
-- name    : DiscreteGroups.sglob.DzType.cellFun_wRev
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:44:15.455136+00:00
-- url     : https://prove2.me/theorems/896901e9-26d1-57b5-9806-eed6748ec4a5
-- title:
--   Dz Type: cell Fun w Rev
-- statement:
--   The Dz Type construction uses the cell Fun w Rev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/CellVecFixed.lean#L32-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/CellVecFixed.lean#L32-L63

import Mathlib
import Definitions.hex_68.hex_e3.Def_Development_DiscreteGroups_GlobalIrreducibility_InCellMulRightIff
import Definitions.hex_8f.hex_e6.Def_Development_DiscreteGroups_GlobalIrreducibility_CellVecFixed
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
variable (hS1 : KOne k (Fin m) ≤ S)
  (hS4 : ∀ y ∈ S, ∀ a, valuation k (((y : GL (Fin m) k) : Matrix (Fin m) (Fin m) k) a a) = 1)
open Classical
include hS1 hS4

theorem DiscreteGroups.sglob.DzType.cellFun_wRev (hS2 : S ≤ KO k (Fin m))
    (hS3 : ∀ y ∈ S, ∀ a b, a < b → valuation k (((y : GL (Fin m) k) : Matrix (Fin m) (Fin m) k) a b) < 1)
    {c : GL (Fin m) k} (hc : c ∈ unipB k (Fin m)) :
    cellFun S (wRev k m * c⁻¹) = if c ∈ KOne k (Fin m) then 1 else 0 := by sorry
