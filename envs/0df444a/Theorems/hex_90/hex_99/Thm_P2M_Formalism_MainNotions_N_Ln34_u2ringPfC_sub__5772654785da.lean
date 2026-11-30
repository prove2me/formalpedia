-- Prove2me | Theorems.hex_90.hex_99.Thm_P2M_Formalism_MainNotions_N_Ln34_u2ringPfC_sub__5772654785da
-- name    : P2M_Formalism_MainNotions_N_Ln34_u2ringPfC_sub__5772654785da
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:14:40.537168+00:00
-- url     : https://prove2.me/theorems/90993f95-cd12-5ed2-98a5-6382e926c230
-- title:
--   P2 M Formalism Main Notions N Ln34 u2ring Pf C sub  5772654785da: P2 M Formalism Main Notions N Ln34 u2ring Pf C sub  5772654785da
-- statement:
--   The P2 M Formalism Main Notions N Ln34 u2ring Pf C sub  5772654785da construction uses the P2 M Formalism Main Notions N Ln34 u2ring Pf C sub  5772654785da property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ConstantCoeffUniformiserZero.lean#L28-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ConstantCoeffUniformiserZero.lean#L28-L35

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

theorem P2M_Formalism_MainNotions_N_Ln34_u2ringPfC_sub__5772654785da {π' : LetA O n} (hπΔ : ∀ δ ∈ W.DelF, W.γA δ π' = π')
    (hπ0 : ∀ i, PowerSeries.constantCoeff (π' i) = 0) :
    ∀ δ ∈ W.DelF, ∀ i (F : PowerSeries O),
      W.γ₀ δ (PowerSeries.subst (π' i) F) = PowerSeries.subst (π' i) F := by sorry

alias «Formalism».«MainNotions».«N».«Ln34».«u2ringPfC_subΔ» := P2M_Formalism_MainNotions_N_Ln34_u2ringPfC_sub__5772654785da
