-- Prove2me | Theorems.hex_ab.hex_69.Thm_Formalism_MainNotions_N_Ln34_frobpin_local
-- name    : Formalism.MainNotions.N.Ln34.frobpin_local
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:54:02.523375+00:00
-- url     : https://prove2.me/theorems/ab69a52d-ff81-59c8-8e64-eb18cf2cb4d2
-- title:
--   Ln34: frobpin local
-- statement:
--   The Ln34 construction uses the frobpin local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FrobPiNPf.lean#L122-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FrobPiNPf.lean#L122-L202

import Definitions.hex_4e.hex_75.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantUniformizer
import Definitions.hex_b8.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapCompZero
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_37.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FrobPiNPf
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
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)

theorem Formalism.MainNotions.N.Ln34.frobpin_local (I : Ideal (LetA O n)) (hI : IsAdicComplete I ↥(W.N T))
    (hφI : ∀ a ∈ I, W.φA a ∈ I) (π' Ep : LetA O n) (u : (LetA O n)ˣ) (s' h' M : ℕ)
    (hφπ : W.φA π' = (u : LetA O n) * π' * Ep ^ s') (hEI : Ep ∈ I) (hsM : h' + 1 ≤ s' * M)
    (hN : ∀ y ∈ W.N T, Ep ^ h' • W.φD T y ∈ W.N T)
    (hπΔ : ∀ δ ∈ W.DelF, W.γA δ π' = π')
    (hunit : IsUnit (algebraMap (LetA O n) W.EE π')) : FrobPiN W T π' M := by sorry
