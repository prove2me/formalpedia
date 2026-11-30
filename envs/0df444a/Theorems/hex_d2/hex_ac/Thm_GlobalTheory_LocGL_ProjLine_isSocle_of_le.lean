-- Prove2me | Theorems.hex_d2.hex_ac.Thm_GlobalTheory_LocGL_ProjLine_isSocle_of_le
-- name    : GlobalTheory.LocGL.ProjLine.isSocle_of_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:52:40.323319+00:00
-- url     : https://prove2.me/theorems/d2acec90-0b9a-58bb-9200-91314a7df725
-- title:
--   Proj Line: is Socle of le
-- statement:
--   The Proj Line construction uses the is Socle of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NonemptyEquivContraOfChar.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NonemptyEquivContraOfChar.lean#L27-L31

import Mathlib
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_33.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InductionContragredient
import Definitions.hex_0a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqSumBallFn
import Definitions.hex_83.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BallFnSubMemOfRadial
import Definitions.hex_ca.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BallFnMemAndOneMemOfSubMem
import Definitions.hex_01.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivContraOfChar
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix Topology
open scoped OnePoint
open GlobalTheory GlobalTheory.LocGL
open GlobalTheory.LocGL.ProjLine
variable {G V W X : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup X]
  [Module ℂ X] {σ : Representation ℂ G W} {π : Representation ℂ G V}

theorem GlobalTheory.LocGL.ProjLine.isSocle_of_le (hσ : σ.IsIrreducible) (f : σ.IntertwiningMap π) (hf : Function.Injective f) (h0 : f.range ≠ ⊤)
    (h : ∀ S : Subrepresentation π, S ≤ f.range ∨ S = ⊤) : IsSocle σ π := by sorry
