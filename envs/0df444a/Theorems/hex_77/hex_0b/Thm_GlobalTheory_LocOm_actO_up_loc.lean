-- Prove2me | Theorems.hex_77.hex_0b.Thm_GlobalTheory_LocOm_actO_up_loc
-- name    : GlobalTheory.LocOm.actO_up_loc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T01:30:06.787149+00:00
-- url     : https://prove2.me/theorems/770b49c2-b69e-53f0-83d2-17a9465093ac
-- title:
--   Loc Om: act O up loc
-- statement:
--   The Loc Om construction uses the act O up loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WeilVacuumLocalModelIntegralMatrixPair.lean#L139-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WeilVacuumLocalModelIntegralMatrixPair.lean#L139-L144

import Mathlib
import Definitions.hex_2f.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LawLoc
import Definitions.hex_3d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsInvariantForm
import Definitions.hex_ba.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardInversePrimeRepsIntegralRightMulHecke
import Definitions.hex_31.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalSelfDualLatticeSplitPlaceDecompositionStatement
import Definitions.hex_ab.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IndexIntegralMatricesInSubstitutionImageStatement
import Definitions.hex_36.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilVacuumLocalModelIntegralMatrixPair
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_Lnk_up

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.LocMod GlobalTheory.LocOm
open GlobalTheory GlobalTheory.LocOm

theorem GlobalTheory.LocOm.actO_up_loc : ∀ (D : D7) (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : Place D k) (S T : HSp D) (Y Y' : Type) [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] (FS : Frame k S.rank Y') (FT : Frame k T.rank Y) (a : GA D S) (ak : GL Y' k) (b : GA D T) (bk : GL Y k), p.IsLoc FS a ak → p.IsLoc FT b bk → ∀ x : Matrix Y Y' k, actO S T a b (p.up FS FT x) = p.up FS FT ((bk : Matrix Y Y k) * x * ((ak⁻¹ : GL Y' k) : Matrix Y' Y' k)) ∧ actO S T a⁻¹ b⁻¹ (p.up FS FT x) = p.up FS FT (((bk⁻¹ : GL Y k) : Matrix Y Y k) * x * (ak : Matrix Y' Y' k)) := by sorry
