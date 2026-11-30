-- Prove2me | Theorems.hex_89.hex_73.Thm_Formalism_MainNotions_N_Ln34_UniversalLiftFrames_pt_fil
-- name    : Formalism.MainNotions.N.Ln34.UniversalLiftFrames.pt_fil
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:04:09.943367+00:00
-- url     : https://prove2.me/theorems/8973a2be-d536-553c-8a1c-45d4bb4e07e9
-- title:
--   Universal Lift Frames: pt fil
-- statement:
--   The Universal Lift Frames construction uses the pt fil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/UniversalLiftFrame.lean#L70-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/UniversalLiftFrame.lean#L70-L98

import Definitions.hex_12.hex_7c.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionHypothesis
import Definitions.hex_1e.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelQPfA
import Definitions.hex_4c.hex_01.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelFPfB
import Definitions.hex_ea.hex_7c.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_U3upPfFilCAnti
import Definitions.hex_e1.hex_42.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_SatDVR
import Definitions.hex_50.hex_c6.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_Imports
import Definitions.hex_f7.hex_5f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_AevalMemOfStable
import Definitions.hex_43.hex_3e.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DecompCoord
import Definitions.hex_26.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_UniversalLiftFrame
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

theorem Formalism.MainNotions.N.Ln34.UniversalLiftFrames.pt_fil {T : LocLat G Qp LL O} (Pt : ZMod n → LL → (K →ₐ[Qp] LL) → Prop)
    (π' Eπ : LetA O n) (h' M : ℕ) (c : ZMod n)
    (hM5 : ∀ x ∈ LamLA W T π' Eπ h' c ⊤, γLA W T π' c x - x ∈ NL W T Pt π' Eπ h' c →
      ∀ τ ζ, Pt c ζ τ → ∀ f, ExpL W T π' Eπ h' c ζ x f → ∀ i : ℤ, i ≠ 0 →
        f i ∈ Formalism.MainNotions.DeltaInvariantLattices.FilC (PD := PD) T τ (-i))
    {r : ℕ} (bL : Basis (Fin r) O (LcQ W T π' c)) (rep : Fin r → W.DD T)
    (hrep : ∀ k, rep k ∈ NcS W T (c - 1)) (hbrep : ∀ k, bL k = mkL W T π' c (rep k) (hrep k))
    (b₀ : LA W T π' c) (hb₀ : b₀ ∈ LamLA W T π' Eπ h' c ⊤) (hγb : γLA W T π' c b₀ - b₀ ∈ NL W T Pt π' Eπ h' c)
    (g : Fin r → LetA O n) (hg : ∀ i, g i ∈ W.AΔ)
    (hgeq : ∀ i, algebraMap (LetA O n) W.EE (Eπ ^ h') * TensorProduct.equivFinsuppOfBasisRight bL b₀ i =
      algebraMap (LetA O n) W.EE ((letE c : LetA O n) * g i))
    (τ : K →ₐ[Qp] LL) (ζ : LL) (hpt : Pt c ζ τ)
    (h0 : PowerSeries.constantCoeff (W.lev c ζ Eπ) = 0) (h1 : PowerSeries.coeff 1 (W.lev c ζ Eπ) ≠ 0) :
    ∀ t : ℤ, t ≠ 0 → Phi W T c ζ rep (fun i => ev W c ζ Eπ h' (g i) t) ∈
      Formalism.MainNotions.DeltaInvariantLattices.FilC (PD := PD) T τ (-t) := by sorry
