-- Prove2me | Theorems.hex_b0.hex_78.Thm_Formalism_MainNotions_N_Ln34_UniversalLiftFrames_gam_b
-- name    : Formalism.MainNotions.N.Ln34.UniversalLiftFrames.gam_b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:04:13.054333+00:00
-- url     : https://prove2.me/theorems/b078aa85-7e3a-5089-ac88-b54f33310ee6
-- title:
--   Universal Lift Frames: gam b
-- statement:
--   The Universal Lift Frames construction uses the gam b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/UniversalLiftFrame.lean#L27-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/UniversalLiftFrame.lean#L27-L50

import Definitions.hex_12.hex_7c.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionHypothesis
import Definitions.hex_1e.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelQPfA
import Definitions.hex_4c.hex_01.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelFPfB
import Definitions.hex_ea.hex_7c.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_U3upPfFilCAnti
import Definitions.hex_e1.hex_42.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_SatDVR
import Definitions.hex_50.hex_c6.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_Imports
import Definitions.hex_f7.hex_5f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_AevalMemOfStable
import Definitions.hex_43.hex_3e.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DecompCoord
import Definitions.hex_26.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_UniversalLiftFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.UniversalLiftFrames
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.N.Ln34 TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
variable {W}

theorem Formalism.MainNotions.N.Ln34.UniversalLiftFrames.gam_b {T : LocLat G Qp LL O} (Pt : ZMod n → LL → (K →ₐ[Qp] LL) → Prop)
    (π' Eπ : LetA O n) (h' M σ : ℕ) (c : ZMod n) (α : FrA W π' Eπ h' M c) (β : FrB W π' Eπ h' M c)
    (hIF : IsFrame W Pt π' Eπ h' M σ c α β)
    (hcr : IsCrys PD T.ρ) (hjump : ∀ τ, JumpsInV PD T.ρ τ (Set.Icc (-(h' : ℤ)) h'))
    (hMF : ModelF W T Pt π' Eπ h' M c α β) (hM1 : 1 ≤ M)
    {uE uE' : LetA O n} (huE'Δ : uE' ∈ W.AΔ) (huu : uE' * uE = 1) (hγE : W.γA W.gamK Eπ = uE * Eπ)
    (w : W.DD T) (hw : w ∈ InvS W T π' Eπ h' 1 c) (b₀ : LA W T π' c) (hb₀ : b₀ ∈ LamLA W T π' Eπ h' c ⊤)
    (hβ : β T ⟨w, (Submodule.mem_inf.mp hw).1⟩ = mkLA W T π' Eπ h' M c b₀ hb₀) :
    γLA W T π' c b₀ - b₀ ∈ piNL W T Pt π' Eπ h' c 1 := by sorry
