-- Prove2me | Theorems.hex_8c.hex_37.Thm_Formalism_MainNotions_N_Ln34_FrobeniusSpanLemma_phii_EE
-- name    : Formalism.MainNotions.N.Ln34.FrobeniusSpanLemma.phii_EE
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:23:16.07233+00:00
-- url     : https://prove2.me/theorems/8c37535e-315c-5f25-846d-33ad60f01f9e
-- title:
--   Frobenius Span Lemma: phii EE
-- statement:
--   The Frobenius Span Lemma construction uses the phii EE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/PhibOLComplete.lean#L369-L423
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/PhibOLComplete.lean#L369-L423

import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_20.hex_88.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_PhibOLComplete
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e9.hex_d0.Thm_Formalism_MainNotions_LiftingTheory_phii_EE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.FrobeniusSpanLemma
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.LiftingTheory
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}

theorem Formalism.MainNotions.N.Ln34.FrobeniusSpanLemma.phii_EE (W : LocWach PD LL O v n) [IsAdicComplete (Ideal.span {((PD.p : ℕ) : O)}) O]
    (c : Fin PD.p → W.EE)
    (h : ∑ k : Fin PD.p, (algebraMap (LetA O n) W.EE letπ) ^ (k : ℕ) * W.φE (c k) = 0) :
    ∀ k, c k = 0 := by sorry
