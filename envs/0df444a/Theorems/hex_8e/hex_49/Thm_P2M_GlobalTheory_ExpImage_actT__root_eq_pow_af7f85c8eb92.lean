-- Prove2me | Theorems.hex_8e.hex_49.Thm_P2M_GlobalTheory_ExpImage_actT__root_eq_pow_af7f85c8eb92
-- name    : P2M_GlobalTheory_ExpImage_actT__root_eq_pow_af7f85c8eb92
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T15:16:14.793345+00:00
-- url     : https://prove2.me/theorems/8e496f77-f582-58d1-95d9-5d574f58264c
-- title:
--   P2 M Global Theory Exp Image act T  root eq pow af7f85c8eb92: P2 M Global Theory Exp Image act T  root eq pow af7f85c8eb92
-- statement:
--   The P2 M Global Theory Exp Image act T  root eq pow af7f85c8eb92 construction uses the P2 M Global Theory Exp Image act T  root eq pow af7f85c8eb92 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicActionOnRootTower.lean#L29-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicActionOnRootTower.lean#L29-L50

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_c6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMulMemLatIff
import Definitions.hex_e8.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicActionOnRootTower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ExpImage
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc

theorem P2M_GlobalTheory_ExpImage_actT__root_eq_pow_af7f85c8eb92 : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (g : GQ l)
    (u : ℕ), (P.χQ g : ℚ_[l]) = (u : ℚ_[l]) →
      ∀ j : ℕ, AI.actT g (AI.εroot j) = AI.εroot j ^ u := by sorry

alias «GlobalTheory».«ExpImage».«actT_εroot_eq_pow» := P2M_GlobalTheory_ExpImage_actT__root_eq_pow_af7f85c8eb92
