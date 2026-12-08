-- Prove2me | Theorems.hex_5d.hex_5a.Thm_GlobalTheory_T_exists_scalar_preservesIntegralMatricesSubst
-- name    : GlobalTheory.T.exists_scalar_preservesIntegralMatricesSubst
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T00:42:14.737123+00:00
-- url     : https://prove2.me/theorems/5d5a0cdb-585d-56a4-9924-8390518c504a
-- title:
--   T: exists scalar preserves Integral Matrices Subst
-- statement:
--   The T construction uses the exists scalar preserves Integral Matrices Subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsScalarPreservesIntegralMatricesSubstStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsScalarPreservesIntegralMatricesSubstStatement.lean#L6-L7

import Mathlib
import Definitions.hex_63.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsScalarPreservesIntegralMatricesSubst
import Definitions.hex_2f.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LawLoc
import Definitions.hex_9d.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsScalarPreservesIntegralMatricesSubstStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.LocMod GlobalTheory.LocOm
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_scalar_preservesIntegralMatricesSubst : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (Y Y' : Type) [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] (gk : GL Y' k) (hk : GL Y k), ∃ c : kˣ, ∀ zk : GL Y k, (zk : Matrix Y Y k) = (c : k) • (1 : Matrix Y Y k) → Enl gk (hk * zk⁻¹) ∧ Enl (1 : GL Y' k) zk⁻¹ := by sorry
