-- Prove2me | Theorems.hex_55.hex_e9.Thm_P2M_Formalism_MainNotions_N_Ln34_framepf___JP_f2a587178aa1
-- name    : P2M_Formalism_MainNotions_N_Ln34_framepf___JP_f2a587178aa1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:35:16.262225+00:00
-- url     : https://prove2.me/theorems/55e9a355-2bb4-5583-81e1-10ea7123c529
-- title:
--   P2 M Formalism Main Notions N Ln34 framepf   JP f2a587178aa1: P2 M Formalism Main Notions N Ln34 framepf   JP f2a587178aa1
-- statement:
--   The P2 M Formalism Main Notions N Ln34 framepf   JP f2a587178aa1 construction uses the P2 M Formalism Main Notions N Ln34 framepf   JP f2a587178aa1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FramePfEqv.lean#L212-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FramePfEqv.lean#L212-L219

import Definitions.hex_92.hex_63.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfNat
import Definitions.hex_92.hex_80.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GradNPfB
import Definitions.hex_23.hex_a3.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfEqv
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {W : LocWach PD LL O v n}
variable {T : LocLat G Qp LL O} (π' Eπ : LetA O n) (h' M : ℕ) (c : ZMod n)
variable {f t t' : LetA O n} (hfΔ : f ∈ W.AΔ) (hf : W.γA W.gamK π' = π' * f)
    (htΔ : t ∈ W.AΔ) (ht : W.γA W.gamK Eπ = Eπ * t)
    (ht'Δ : t' ∈ W.AΔ) (ht' : Eπ = W.γA W.gamK Eπ * t')
include hfΔ hf htΔ ht

theorem P2M_Formalism_MainNotions_N_Ln34_framepf___JP_f2a587178aa1 {y : W.DD T} (hy : y ∈ JP W T π' Eπ h' M c) :
    W.γD T W.gamK y ∈ JP W T π' Eπ h' M c := by sorry

alias «Formalism».«MainNotions».«N».«Ln34».«framepf_γ_JP» := P2M_Formalism_MainNotions_N_Ln34_framepf___JP_f2a587178aa1
