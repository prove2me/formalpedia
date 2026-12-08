-- Prove2me | Theorems.hex_b1.hex_c1.Thm_GlobalTheory_LocOm_exists_common_integral_multiplier
-- name    : GlobalTheory.LocOm.exists_common_integral_multiplier
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T22:31:25.391944+00:00
-- url     : https://prove2.me/theorems/b1c13339-e825-5fdc-88d2-b4c2fa312e57
-- title:
--   Loc Om: exists common integral multiplier
-- statement:
--   The Loc Om construction uses the exists common integral multiplier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsScalarPreservesIntegralMatricesSubst.lean#L19-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsScalarPreservesIntegralMatricesSubst.lean#L19-L27

import Mathlib
import Definitions.hex_2f.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LawLoc
import Definitions.hex_63.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsScalarPreservesIntegralMatricesSubst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.LocMod GlobalTheory.LocOm
noncomputable section
open GlobalTheory GlobalTheory.LocOm

theorem GlobalTheory.LocOm.exists_common_integral_multiplier {k : Type} [Field k] [ValuativeRel k]
    {ι : Type} [Fintype ι] (f : ι → k) :
    ∃ c : k, c ≠ 0 ∧ c ∈ 𝒪[k] ∧ ∀ i, c * f i ∈ 𝒪[k] := by sorry
