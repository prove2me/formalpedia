-- Prove2me | Theorems.hex_c2.hex_fb.Thm_GlobalTheory_BSP_LevH_descent_at_level
-- name    : GlobalTheory.BSP.LevH.descent_at_level
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:41:51.84188+00:00
-- url     : https://prove2.me/theorems/c2fb9cb4-dc7b-5224-ae81-fb15fb9ac2c3
-- title:
--   Lev H: descent at level
-- statement:
--   The Lev H construction uses the descent at level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/StratifiedPhiModuleDescentFiniteLevel.lean#L99-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/StratifiedPhiModuleDescentFiniteLevel.lean#L99-L109

import Mathlib
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdIPowLe
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DescentFreeModuleCocycleStatement
import Definitions.hex_4f.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrismPushoutModAdicPowUniversalStatement
import Definitions.hex_5b.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StratifiedPhiModuleDescentFiniteLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.LevH

theorem GlobalTheory.BSP.LevH.descent_at_level : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (d : ℕ) (S : Strat bk d) (B C D : Obj l ↥(OL K)) (h : Hom B C) (f : Hom bk.prism C) (p q : Hom C D), Cover h → IsPO h h p q → ∀ m : ℕ, letI := (qmap h m).toAlgebra; ∃ N : Submodule (B.A ⧸ adI B ^ m) (Fin d → C.A ⧸ adI C ^ m), (∀ z, z ∈ N ↔ (fun i => qmap p m (z i)) = ((S.ε (p.comp f) (q.comp f)).map (Ideal.Quotient.mk (adI D ^ m))).mulVec fun i => qmap q m (z i)) ∧ Module.Finite (B.A ⧸ adI B ^ m) ↥N ∧ Module.Projective (B.A ⧸ adI B ^ m) ↥N ∧ IsBaseChange (C.A ⧸ adI C ^ m) N.subtype := by sorry
