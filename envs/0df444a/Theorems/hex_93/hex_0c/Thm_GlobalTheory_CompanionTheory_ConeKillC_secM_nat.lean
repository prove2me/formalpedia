-- Prove2me | Theorems.hex_93.hex_0c.Thm_GlobalTheory_CompanionTheory_ConeKillC_secM_nat
-- name    : GlobalTheory.CompanionTheory.ConeKillC.secM_nat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T13:20:38.255581+00:00
-- url     : https://prove2.me/theorems/930c5a3a-5477-5d6a-b468-ee8e0e2ab9f8
-- title:
--   Cone Kill C: sec M nat
-- statement:
--   The Cone Kill C construction uses the sec M nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemBOfSub.lean#L249-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemBOfSub.lean#L249-L267

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_6a.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemBOfSub
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeKillC
universe w
variable {R : Type} [CommRing R]
variable {K L : Cx.{w} R}
variable {K' L' : Cx.{w} R}

theorem GlobalTheory.CompanionTheory.ConeKillC.secM_nat (t : AD K L) (t' : AD K' L') (f : Cx.Hom K K' (RingHom.id R)) (g : Cx.Hom L L' (RingHom.id R))
    (hc : ∀ n x, t'.r n (f.f n x) = g.f (n + 1) (t.r n x)) (u : NH t) (u' : NH t') (c : ℕ) (l : K.H c →ₗ[R] L.H c)
    (l' : K'.H c →ₗ[R] L'.H c) (hu : ∀ x, u'.h c (f.f c x) = g.f c (u.h c x))
    (hl : ∀ y, l' (f.mapH c y) = g.mapH c (l y)) (y : K.H c) :
    secM t' u' c l' (f.mapH c y) = (coneHom t t' f g hc).mapH c (secM t u c l y) := by sorry
