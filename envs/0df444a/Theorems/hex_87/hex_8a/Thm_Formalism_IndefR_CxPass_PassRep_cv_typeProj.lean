-- Prove2me | Theorems.hex_87.hex_8a.Thm_Formalism_IndefR_CxPass_PassRep_cv_typeProj
-- name    : Formalism.IndefR.CxPass.PassRep.cv_typeProj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T12:06:51.999879+00:00
-- url     : https://prove2.me/theorems/878aebd3-396d-57bf-82d9-05aedab067eb
-- title:
--   Pass Rep: cv type Proj
-- statement:
--   The Pass Rep construction uses the cv type Proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxPassRep.lean#L235-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxPassRep.lean#L235-L253

import Mathlib
import Definitions.hex_15.hex_fc.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSk
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_6c.hex_72.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx Formalism.L2.GlobalTheoryTheory.DivPassage
open Formalism.IndefR.CxPass.PassRep
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  (B : BlockDat K G Pl0)

theorem Formalism.IndefR.CxPass.PassRep.cv_typeProj (X : Finset (G → K)) (Z : Submodule K B.S.Forms)
    (ρ : G → Matrix (Fin (B.dZ ⟨X, ⊥, 1⟩ Z)) (Fin (B.dZ ⟨X, ⊥, 1⟩ Z)) K)
    (hρ : ∀ g x, cv B ⟨X, ⊥, 1⟩ Z ((ρ g).mulVec x) = (B.S.actMat B.r g).mulVec (cv B ⟨X, ⊥, 1⟩ Z x))
    (P : Subgroup G) (ψ : P →* Kˣ) (y : Fin (B.dZ ⟨X, ⊥, 1⟩ Z) → K) :
    haveI : Fintype P := Fintype.ofFinite P
    cv B ⟨X, ⊥, 1⟩ Z ((((Nat.card P : K)⁻¹) • ∑ h : P, (((ψ h)⁻¹ : Kˣ) : K) • ρ (h : G)).mulVec y) =
      (B.S.gaMat B.r (lvlIdem P ψ)).mulVec (cv B ⟨X, ⊥, 1⟩ Z y) := by sorry
