-- Prove2me | Theorems.hex_54.hex_85.Thm_P2M_Formalism_MainNotions_N_Ln34_ModelFPf_LamLA___bccc3cc2cd2d
-- name    : P2M_Formalism_MainNotions_N_Ln34_ModelFPf_LamLA___bccc3cc2cd2d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:37:54.305006+00:00
-- url     : https://prove2.me/theorems/54859695-adb2-56de-9e30-03e11f8922df
-- title:
--   P2 M Formalism Main Notions N Ln34 Model FPf Lam LA   bccc3cc2cd2d: P2 M Formalism Main Notions N Ln34 Model FPf Lam LA   bccc3cc2cd2d
-- statement:
--   The P2 M Formalism Main Notions N Ln34 Model FPf Lam LA   bccc3cc2cd2d construction uses the P2 M Formalism Main Notions N Ln34 Model FPf Lam LA   bccc3cc2cd2d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ModelFPfB.lean#L126-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ModelFPfB.lean#L126-L133

import Definitions.hex_49.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelFPfA
import Definitions.hex_b8.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapCompZero
import Definitions.hex_4c.hex_01.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelFPfB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.ModelFPf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.N.Ln34 TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
    (T : LocLat G Qp LL O) (π' Eπ : LetA O n) (h' : ℕ) (c : ZMod n)

theorem P2M_Formalism_MainNotions_N_Ln34_ModelFPf_LamLA___bccc3cc2cd2d {u u' : LetA O n} (hu' : u' ∈ W.AΔ) (huu : u' * u = 1)
    (hγE : W.γA W.gamK Eπ = u * Eπ) {x : LA W T π' c} (hx : x ∈ LamLA W T π' Eπ h' c ⊤) :
    γLA W T π' c x ∈ LamLA W T π' Eπ h' c ⊤ := by sorry

alias «Formalism».«MainNotions».«N».«Ln34».«ModelFPf».«LamLA_γ» := P2M_Formalism_MainNotions_N_Ln34_ModelFPf_LamLA___bccc3cc2cd2d
