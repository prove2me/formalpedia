-- Prove2me | Theorems.hex_68.hex_4c.Thm_GlobalTheory_FunObj_LocTensor_prod_coord
-- name    : GlobalTheory.FunObj.LocTensor.prod_coord
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T13:02:23.403486+00:00
-- url     : https://prove2.me/theorems/684cfd0d-d94d-5508-812b-8301c1c90dd1
-- title:
--   Loc Tensor: prod coord
-- statement:
--   The Loc Tensor construction uses the prod coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHasLocalSmall.lean#L273-L299
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHasLocalSmall.lean#L273-L299

import Mathlib
import Definitions.hex_3e.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsNotRelZero
import Definitions.hex_70.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationLeOneOfMem
import Definitions.hex_b4.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnderMemAndPlaceAboveEqOfMem
import Definitions.hex_9b.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHasLocalSmall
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
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.LocTensor
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames Formalism.L2.DIV ValuativeRel GlobalTheory.PlaceModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
variable {D : D7}
variable {S T : HSp D} {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)}
  {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
variable {T₀ : Type} {L : LevCh D T₀} {sc : Consts} {G : GridData L sc}

theorem GlobalTheory.FunObj.LocTensor.prod_coord (B : Frames G) (t : T₀) {X M Y : ℕ × ℕ} (hX : X.1 ≤ D.R.m ∧ X.2 ≤ D.R.m) (hM : M.1 ≤ D.R.m ∧ M.2 ≤ D.R.m)
    (hY : Y.1 ≤ D.R.m ∧ Y.2 ≤ D.R.m) {n : Pl D.host.E → ℕ}
    {Φ : ∀ w, Matrix (Fin ((locGrid G t w).rank M)) (Fin ((locGrid G t w).rank X) ⊕ Fin ((locGrid G t w).rank Y)) (Kw w) → ℂ}
    (hΦ : ∀ w ∈ locPl G t, IsNatDatum (unifAt w) (n w) (Φ w))
    (F : Mx D (G.V (.grid X.1 X.2)).rank (G.V (.grid M.1 M.2)).rank → Mx D (G.V (.grid M.1 M.2)).rank (G.V (.grid Y.1 Y.2)).rank → ℂ)
    (hF : F = fun x₁ x₂ => ∏ w ∈ locPl G t, Φ w (fromCols (B.coord t w hX hM (x₁.map fun a => cpt w (toEAf D a)))
        (B.coord t w hM hY (x₂.map fun a => cpt w (toEAf D a)))ᵀ)) :
    (∀ x y u v, (∀ w ∈ locPl G t, GivenAdm.CongM (unifAt w ^ n w) (locM (B.β X.1 X.2) (B.β M.1 M.2) w u)) →
      (∀ w ∈ locPl G t, GivenAdm.CongM (unifAt w ^ n w) (locM (B.β M.1 M.2) (B.β Y.1 Y.2) w v)) → F (x + u) (y + v) = F x y) ∧
    ∀ x y, F x y ≠ 0 → ∀ w ∈ locPl G t, (∀ i j, locM (B.β X.1 X.2) (B.β M.1 M.2) w x i j ∈ 𝒪[Kw w]) ∧
      ∀ i j, locM (B.β M.1 M.2) (B.β Y.1 Y.2) w y i j ∈ 𝒪[Kw w] := by sorry
