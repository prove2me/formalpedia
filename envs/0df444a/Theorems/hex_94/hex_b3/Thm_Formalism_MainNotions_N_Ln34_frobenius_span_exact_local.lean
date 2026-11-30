-- Prove2me | Theorems.hex_94.hex_b3.Thm_Formalism_MainNotions_N_Ln34_frobenius_span_exact_local
-- name    : Formalism.MainNotions.N.Ln34.frobenius_span_exact_local
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:45:49.811793+00:00
-- url     : https://prove2.me/theorems/94b3c015-e57c-53a4-a4cf-ebe7cfdad8ac
-- title:
--   Ln34: frobenius span exact local
-- statement:
--   The Ln34 construction uses the frobenius span exact local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FrobeniusSpanDecomposition.lean#L90-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FrobeniusSpanDecomposition.lean#L90-L142

import Definitions.hex_4e.hex_75.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantUniformizer
import Definitions.hex_b8.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapCompZero
import Definitions.hex_ca.hex_d8.Def_Formalism_SharpRestriction_LevelLetterCocycles_FontExAll
import Definitions.hex_20.hex_88.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_PhibOLComplete
import Definitions.hex_45.hex_00.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FrobeniusSpanDecomposition
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}

theorem Formalism.MainNotions.N.Ln34.frobenius_span_exact_local (W : LocWach PD LL O v n) [IsAdicComplete (Ideal.span {((PD.p : ℕ) : O)}) O]
    {T Tp T'' : LocLat G Qp LL O} (ι : LatHom T.L Tp.L) (π : LatHom Tp.L T''.L)
    (π' Eπ : LetA O n) (h' : ℕ) (c'' : IsCrys PD T''.ρ)
    (hinj : Function.Injective (W.map ι))
    (hex : ∀ x, W.map π x = 0 ↔ ∃ y, W.map ι y = x)
    (h4 : ∀ x : W.DD T, W.map ι x ∈ W.N Tp → x ∈ W.N T)
    (hπ' : IsUnit (algebraMap (LetA O n) W.EE π')) :
    KerLam W ι π π' Eπ h' := by sorry
