-- Prove2me | Theorems.hex_94.hex_3f.Thm_GlobalTheory_FrameSubst_isPrimFrame_mul_glLat
-- name    : GlobalTheory.FrameSubst.isPrimFrame_mul_glLat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T15:59:55.755182+00:00
-- url     : https://prove2.me/theorems/943f3a4f-6484-55e1-a9be-970b438bcfdd
-- title:
--   Frame Subst: is Prim Frame mul gl Lat
-- statement:
--   The Frame Subst construction uses the is Prim Frame mul gl Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PrimitiveFrameDatumBlockSubstitution.lean#L42-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PrimitiveFrameDatumBlockSubstitution.lean#L42-L47

import Mathlib
import Definitions.hex_bc.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LiftResMulSub
import Definitions.hex_27.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PrimitiveFrameDatumBlockSubstitution
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix ValuativeRel GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.ExpansionInvariance GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.RootEx
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.TopLevelInv
noncomputable section
open GlobalTheory GlobalTheory.FrameSubst

theorem GlobalTheory.FrameSubst.isPrimFrame_mul_glLat {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    {A D : Type} [Fintype A] [Fintype D] [DecidableEq D] {Λ : Submodule 𝒪[k] (D → k)} (g : GL D k)
    (hg : g ∈ glLat Λ) (X : Matrix A D k) : IsPrimFrame Λ (X * g.val) ↔ IsPrimFrame Λ X := by sorry
