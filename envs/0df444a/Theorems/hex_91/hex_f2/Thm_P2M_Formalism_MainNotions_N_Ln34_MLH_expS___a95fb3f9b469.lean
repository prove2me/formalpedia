-- Prove2me | Theorems.hex_91.hex_f2.Thm_P2M_Formalism_MainNotions_N_Ln34_MLH_expS___a95fb3f9b469
-- name    : P2M_Formalism_MainNotions_N_Ln34_MLH_expS___a95fb3f9b469
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:58:57.530937+00:00
-- url     : https://prove2.me/theorems/91f24123-7906-569d-9cb4-0812ac3c653d
-- title:
--   P2 M Formalism Main Notions N Ln34 MLH exp S   a95fb3f9b469: P2 M Formalism Main Notions N Ln34 MLH exp S   a95fb3f9b469
-- statement:
--   The P2 M Formalism Main Notions N Ln34 MLH exp S   a95fb3f9b469 construction uses the P2 M Formalism Main Notions N Ln34 MLH exp S   a95fb3f9b469 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ModelLPfH.lean#L63-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ModelLPfH.lean#L63-L70

import Definitions.hex_97.hex_7b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelLPfG
import Definitions.hex_25.hex_3b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelLPfH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.MLH
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (Pt : ZMod n → LL → (K →ₐ[Qp] LL) → Prop)
    (π' Eπ : LetA O n) (h' : ℕ) (c : ZMod n)

theorem P2M_Formalism_MainNotions_N_Ln34_MLH_expS___a95fb3f9b469 (ζ : LL) (u : LL) (hlev : ∀ a, W.lev c ζ (W.γA W.gamK a) = PowerSeries.rescale u (W.lev c ζ a))
    {m : ℕ} (a : Fin m → LetA O n) (y : Fin m → W.DD T) (i : ℤ) :
    expS W T c ζ (fun j => W.γA W.gamK (a j)) y i = u ^ i.toNat • expS W T c ζ a y i := by sorry

alias «Formalism».«MainNotions».«N».«Ln34».«MLH».«expS_γ» := P2M_Formalism_MainNotions_N_Ln34_MLH_expS___a95fb3f9b469
