-- Prove2me | Theorems.hex_b5.hex_6c.Thm_Formalism_L2_Geo_FormsPkg_MjSat_all
-- name    : Formalism.L2.Geo.FormsPkg.MjSat.all
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T09:33:39.034746+00:00
-- url     : https://prove2.me/theorems/b56c60a5-7b6f-45f2-a90d-29d3dfeb6227
-- title:
--   Mj Sat: all
-- statement:
--   The Mj Sat construction uses the all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/InstAddCommSemigroupWt.lean#L736-L746
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/InstAddCommSemigroupWt.lean#L736-L746

import Mathlib
import Definitions.hex_3b.hex_0c.Def_Formalism_LocalToGlobal_LatticeGeometry_DegFlLApply
import Definitions.hex_47.hex_ee.Def_Formalism_LocalToGlobal_LatticeGeometry_ArVolEqOfNef
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_a7.hex_6c.Def_Formalism_LocalToGlobal_LatticeGeometry_InstAddCommSemigroupWt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Geo
attribute [instance] FormsPkg.fKO FormsPkg.nfKO FormsPkg.acgC FormsPkg.modC FormsPkg.fdC
  FormsPkg.modOC FormsPkg.towC FormsPkg.acgF FormsPkg.modF
open Formalism.L2.Geo.FormsPkg
variable {D : D7} {G : DV.Geo D.what₂.LL} {NW : ℕ → ℕ} {CompW : ℕ → Type} [∀ j, Fintype (CompW j)]
  {algW : ∀ j, AlgPkg G D.what₂.Tau (NW j) (CompW j)} {PtY : ℕ → ℕ → Type}
  (P : FormsPkg D G NW CompW algW PtY)
variable {j : ℕ}
variable (la : HeightOneSpectrum (𝓞 P.KO)) (y : P.Pt j la)

theorem Formalism.L2.Geo.FormsPkg.MjSat.all {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) {volRec : ℝ} (h : P.MjSat j volRec)
    (w' : WeightFamilies.Wt D j) (hn' : w'.n = D.R.nV) (hw' : wtOf w' = DV.kapW D j) :
    ∃ (s : Submodule P.KO (P.Cusp j w')) (φ : s →ₛₗ[P.sig0] D.what₂.Mj j),
      (∀ {n : ℕ} (v : Fin n → s), LinearIndependent P.KO v → LinearIndependent ℂ (φ ∘ v)) ∧
      Submodule.span ℂ (Set.range φ) = ⊤ ∧
      (D.what₂.MjLat j).carrier ⊆ Set.range φ ∧
      (∀ x : s, (x : P.Cusp j w') ∈ P.Mlat j w' ↔ φ x ∈ (D.what₂.MjLat j).carrier) ∧
      (∀ x : s, ‖φ x‖ = Real.sqrt (volRec * dimKap D j) * P.l2NormAlt j w' P.sig0 x) := by sorry
