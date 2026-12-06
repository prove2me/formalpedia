-- Prove2me | Theorems.hex_81.hex_ea.Thm_P2M_GlobalTheory_FunObj_Comparison__local_factors_9085b5e9d1a7
-- name    : P2M_GlobalTheory_FunObj_Comparison__local_factors_9085b5e9d1a7
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:57:06.682485+00:00
-- url     : https://prove2.me/theorems/81eabb4b-30da-53fb-a0e4-3397915ac749
-- title:
--   P2 M Global Theory Fun Obj Comparison  local factors 9085b5e9d1a7: P2 M Global Theory Fun Obj Comparison  local factors 9085b5e9d1a7
-- statement:
--   The P2 M Global Theory Fun Obj Comparison  local factors 9085b5e9d1a7 construction uses the P2 M Global Theory Fun Obj Comparison  local factors 9085b5e9d1a7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalBlockDetBlockTriangular.lean#L608-L622
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalBlockDetBlockTriangular.lean#L608-L622

import Mathlib
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_c4.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlacesApart
import Definitions.hex_a0.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHatMxHomLatIff
import Definitions.hex_61.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IterPrincipalSpec
import Definitions.hex_95.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockDetBlockTriangular
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.Comparison₂
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw GlobalTheory.FunObj.borelSpaceKw
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts}
open Classical

theorem P2M_GlobalTheory_FunObj_Comparison__local_factors_9085b5e9d1a7 {G : GridData L sc} (B : Frames G) (t : T) {μ₀ : T} (hL : L.Is μ₀) :
    (∀ e : AE D, IsIdemSum e G.pl.W0 → ∀ (i : ℕ) (hi : i < D.R.m) (κ : G.CosAt i)
      (x : Mx D (G.V (.grid i 0)).rank (G.V (.grid (i + 1) 0)).rank), IsHalf e x →
      (x ∈ cosSet e κ ↔ ∀ w ∈ G.pl.W0,
        B.coord t w (X := (i, 0)) (Y := (i + 1, 0)) ⟨hi.le, Nat.zero_le _⟩ ⟨hi, Nat.zero_le _⟩
          (x.map (cpt (D := D) w ∘ toEAf D)) ∈ cosetSet t w B hi κ)) ∧
    (∀ w ∉ G.pl.W0, ∀ (i : ℕ) (hi : i < D.R.m) (κ : G.CosAt i), cosetSet t w B hi κ = {x | IntM x}) ∧
    ∀ (j : ℕ) (hj : j < D.R.m) (b : ℕ) (hb : b = D.R.r + (j + 1) * D.R.t)
      (N : Matrix (Fin b) (Fin (Yc D j).rank) (EAf D)), IsIntM N →
      omegaG (L.datYt t j L.triv) (L.chi (j + 1)) (fun PP => redM PP N) *
          omegaQ (L.Q t) D.R.r (L.xiR t) 1 (fun PP => redM PP N) =
        ∏ w ∈ L.Pg ∪ L.Q t, stepFn L t w j
          ((N.map (cpt (D := D) w)).submatrix (ixOf G t w hb) (ixOf G t w (rank_Yc hj.le))) := by sorry

alias «GlobalTheory».«FunObj».«Comparison₂».«local_factors» := P2M_GlobalTheory_FunObj_Comparison__local_factors_9085b5e9d1a7
