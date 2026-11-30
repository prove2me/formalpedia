-- Prove2me | Theorems.hex_7d.hex_35.Thm_GlobalTheory_BKFinLevel_NatCup_pair_shift
-- name    : GlobalTheory.BKFinLevel.NatCup.pair_shift
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:26:42.796692+00:00
-- url     : https://prove2.me/theorems/7d3590df-42cc-584d-b069-4f8105d67005
-- title:
--   Nat Cup: pair shift
-- statement:
--   The Nat Cup construction uses the pair shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CupDivisibleImageCoboundaryIffFiniteLevel.lean#L48-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CupDivisibleImageCoboundaryIffFiniteLevel.lean#L48-L55

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_e3.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamificationTwoAndConjugationAtQAndD
import Definitions.hex_55.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IoLMk
import Definitions.hex_56.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CupDivisibleImageCoboundaryIffFiniteLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
noncomputable section
open GlobalTheory GlobalTheory.BKFinLevel GlobalTheory.BKFinLevel.NatCup
variable {G : Type} [Group G] {LL : Type} [Field LL] {O : Type} [CommRing O] [Algebra O LL]
  {V : Type} [AddCommGroup V] [Module LL V] [Module O V] [IsScalarTower O LL V]
  {ρ : Representation LL G V}

theorem GlobalTheory.BKFinLevel.NatCup.pair_shift {V' : Type} [AddCommGroup V'] [Module LL V'] (m : V →ₗ[LL] V' →ₗ[LL] LL)
    (f : V' →ₗ[LL] V') (a t â : V) (w y : V') (c π k u v : LL) (hâ : â = a + π • t)
    (hk : c * π = k) (hu : m a (f (w - c • y)) = u) (hv : m t (f y) = v) :
    u - k * v = m a (f w) - c * m â (f y) := by sorry
