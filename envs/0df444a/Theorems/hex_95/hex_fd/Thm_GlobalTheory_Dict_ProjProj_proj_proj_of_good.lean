-- Prove2me | Theorems.hex_95.hex_fd.Thm_GlobalTheory_Dict_ProjProj_proj_proj_of_good
-- name    : GlobalTheory.Dict.ProjProj.proj_proj_of_good
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:20:56.417562+00:00
-- url     : https://prove2.me/theorems/95fd66f7-601a-5838-9765-eaa6200cdad0
-- title:
--   Proj Proj: proj proj of good
-- statement:
--   The Proj Proj construction uses the proj proj of good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ProjProjOfGood.lean#L19-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ProjProjOfGood.lean#L19-L46

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_a3.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndexStatement
import Definitions.hex_6b.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ProjProjOfGood
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.ProjProj
open GlobalTheory.SW.TensVac

theorem GlobalTheory.Dict.ProjProj.proj_proj_of_good {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ}
    {X : Data E r} {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} (idx : Fin g ≃ X.Ψ × Fin r)
    (hs : IsSympl X bas) (hn : Even n) {w : E}
    {A₁ A₂ A₃ : AddSubgroup (Matrix (Fin n) (Fin r) E)} (h₂ : Good X w A₂) (h₃ : Good X w A₃)
    (hle : A₂ ≤ (A₂ ⊓ A₁) ⊔ (A₂ ⊓ A₃)) {v : TF n g} (hv : IsVac X bas w A₁ v) :
    projA X bas w A₃ (projA X bas w A₂ v) = projA X bas w A₃ v := by sorry
