-- Prove2me | Theorems.hex_4a.hex_b5.Thm_P2M_GlobalTheory_TateOrthV_cocycle_mem_coboundaries_of_tate_orthogonal__ba80837bb45a
-- name    : P2M_GlobalTheory_TateOrthV_cocycle_mem_coboundaries_of_tate_orthogonal__ba80837bb45a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:14:34.489957+00:00
-- url     : https://prove2.me/theorems/4ab58fdb-8585-5e43-960d-ceb4d87730ed
-- title:
--   P2 M Global Theory Tate Orth V cocycle mem coboundaries of tate orthogonal  ba80837bb45a: P2 M Global Theory Tate Orth V cocycle mem coboundaries of tate orthogonal  ba80837bb45a
-- statement:
--   The P2 M Global Theory Tate Orth V cocycle mem coboundaries of tate orthogonal  ba80837bb45a construction uses the P2 M Global Theory Tate Orth V cocycle mem coboundaries of tate orthogonal  ba80837bb45a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CocycleMemCoboundariesOfTateOrthogonal.lean#L50-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CocycleMemCoboundariesOfTateOrthogonal.lean#L50-L177

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_e3.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamificationTwoAndConjugationAtQAndD
import Definitions.hex_ce.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteH1PeriodDatum
import Definitions.hex_76.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeDualPairingCyclotomic
import Definitions.hex_2d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMutuallyDualStableLatticesStatement
import Definitions.hex_ba.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CocycleMemCoboundariesOfTateOrthogonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open GlobalTheory GlobalTheory.TateOrthV

theorem P2M_GlobalTheory_TateOrthV_cocycle_mem_coboundaries_of_tate_orthogonal__ba80837bb45a : Formalism.GaloisCohomology.LocalTateDualityK → ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (K : FinExt l) (LL : Type) [Field LL] [Algebra ℚ_[l] LL] [TopologicalSpace LL] (O : Type) [CommRing O] [Algebra O LL], GoodO (Qp := ℚ_[l]) LL O → ∀ (A A' : GRep ↥(GK K) ℚ_[l] LL O) (m : A.V →ₗ[LL] A'.V →ₗ[LL] LL), IsDual1 (P.PD K) A.ρ A'.ρ m → ∀ b ∈ continuousCocycles A'.ρ, (∀ a ∈ continuousCocycles A.ρ, CobL (P.PD K) (cupL A'.ρ m a b)) → b ∈ B1 A'.ρ := by sorry

alias «GlobalTheory».«TateOrthV».«cocycle_mem_coboundaries_of_tate_orthogonal'» := P2M_GlobalTheory_TateOrthV_cocycle_mem_coboundaries_of_tate_orthogonal__ba80837bb45a
