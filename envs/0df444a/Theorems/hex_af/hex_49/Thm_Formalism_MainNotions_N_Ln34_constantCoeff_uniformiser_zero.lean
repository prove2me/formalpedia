-- Prove2me | Theorems.hex_af.hex_49.Thm_Formalism_MainNotions_N_Ln34_constantCoeff_uniformiser_zero
-- name    : Formalism.MainNotions.N.Ln34.constantCoeff_uniformiser_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:22:35.297585+00:00
-- url     : https://prove2.me/theorems/af49a9a9-3bb8-43fe-ac63-c9c15470078e
-- title:
--   Ln34: constant Coeff uniformiser zero
-- statement:
--   The Ln34 construction uses the constant Coeff uniformiser zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ConstantCoeffUniformiserZero.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ConstantCoeffUniformiserZero.lean#L23-L26

import Mathlib
import Definitions.hex_e9.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_U2ringPfBSingleMem
import Definitions.hex_59.hex_0c.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ConstantCoeffUniformiserZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)

theorem Formalism.MainNotions.N.Ln34.constantCoeff_uniformiser_zero {s' : ℕ} {π' : LetA O n} (w : (LetA O n)ˣ) (hw : π' = (w : LetA O n) * letπ ^ s')
    (hs : 1 ≤ s') (i : ZMod n) : PowerSeries.constantCoeff (π' i) = 0 := by sorry
