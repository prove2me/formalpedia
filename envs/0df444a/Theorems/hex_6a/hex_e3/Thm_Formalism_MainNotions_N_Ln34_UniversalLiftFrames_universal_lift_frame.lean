-- Prove2me | Theorems.hex_6a.hex_e3.Thm_Formalism_MainNotions_N_Ln34_UniversalLiftFrames_universal_lift_frame
-- name    : Formalism.MainNotions.N.Ln34.UniversalLiftFrames.universal_lift_frame
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:04:15.535345+00:00
-- url     : https://prove2.me/theorems/6ae3bec0-3eb2-54e7-bdff-1af1bca7aa39
-- title:
--   Universal Lift Frames: universal lift frame
-- statement:
--   The Universal Lift Frames construction uses the universal lift frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/UniversalLiftFrame.lean#L102-L563
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/UniversalLiftFrame.lean#L102-L563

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
set_option maxHeartbeats 1000000

theorem Formalism.MainNotions.N.Ln34.UniversalLiftFrames.universal_lift_frame [IsDomain O] (hdvr : IsDiscreteValuationRing O) (hfr : IsFractionRing O LL)
    {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L) (Pt : ZMod n → LL → (K →ₐ[Qp] LL) → Prop)
    (π' Eπ : LetA O n) (h' M σ : ℕ) (c : ZMod n) (S η m : ℕ) (up : (K →ₐ[Qp] LL) → Bool)
    (b : (K →ₐ[Qp] LL) → ℕ) (α : FrA W π' Eπ h' M c) (β : FrB W π' Eπ h' M c)
    (hIF : IsFrame W Pt π' Eπ h' M σ c α β)
    (hcr : IsCrys PD T₂.ρ) (hjump : ∀ τ, JumpsInV PD T₂.ρ τ (Set.Icc (-(h' : ℤ)) h'))
    (hMF : ModelF W T₂ Pt π' Eπ h' M c α β) (hML : ModelL W T₂ Pt π' Eπ h' M c) (hM1 : 1 ≤ M)

    (hEΔ : Eπ ∈ W.AΔ) (hπΔ : π' ∈ W.AΔ)
    (hEu : IsUnit (algebraMap (LetA O n) W.EE Eπ)) (hπu : IsUnit (algebraMap (LetA O n) W.EE π'))
    (hgam : W.gamK = W.gam)
    (hγE : ∃ uE ∈ W.AΔ, ∃ uE' ∈ W.AΔ, uE' * uE = 1 ∧ W.γA W.gam Eπ = uE * Eπ)
    (hγπ : ∃ uπ ∈ W.AΔ, W.γA W.gam π' = π' * uπ)

    (τs : Finset (K →ₐ[Qp] LL)) (hτs : ∀ τ ζ, Pt c ζ τ → τ ∈ τs) (hcard : τs.card ≤ finrank K₀ K)
    (hPo : ∀ τ ζ, Pt c ζ τ → Formalism.MainNotions.DeltaInvariantLattices.OverLetter W τ c)
    (hb : ∀ τ, 0 < b τ) (hbS : ∀ τ, b τ + S ≤ h')

    (hlevE : ∀ τ ζ, Pt c ζ τ → PowerSeries.constantCoeff (W.lev c ζ Eπ) = 0 ∧
      PowerSeries.coeff 1 (W.lev c ζ Eπ) ≠ 0)
    (hlevπ : ∀ τ ζ, Pt c ζ τ → PowerSeries.constantCoeff (W.lev c ζ π') ≠ 0)
    (hlevγ : ∀ τ ζ, Pt c ζ τ → ∀ a : LetA O n, W.lev c ζ (W.γA W.gam a) =
      PowerSeries.rescale (algebraMap O LL ((Formalism.MainNotions.DeltaInvariantLattices.uU W : Oˣ) : O)) (W.lev c ζ a))

    (r : ℕ) (bL : Basis (Fin r) O (LcQ W T₂ π' c)) (rep : Fin r → W.DD T₂)
    (hrep : ∀ k, rep k ∈ NcS W T₂ (c - 1)) (hbrep : ∀ k, bL k = mkL W T₂ π' c (rep k) (hrep k))
    (hvadd : ∀ τ ζ, Pt c ζ τ → ∀ x y, x ∈ NcS W T₂ (c - 1) → y ∈ NcS W T₂ (c - 1) →
      valAt W T₂ c ζ (x + y) = valAt W T₂ c ζ x + valAt W T₂ c ζ y)
    (hvsmul : ∀ τ ζ, Pt c ζ τ → ∀ (a : O) x, x ∈ NcS W T₂ (c - 1) →
      valAt W T₂ c ζ (a • x) = algebraMap O LL a • valAt W T₂ c ζ x)
    (hvpt : ∀ τ ζ ζ', Pt c ζ τ → Pt c ζ' τ → ∀ k, valAt W T₂ c ζ (rep k) = valAt W T₂ c ζ' (rep k))
    (hUPz : ∀ τ ζ, Pt c ζ τ → up τ = true → ∀ i : ℤ, i < -((b τ : ℤ) + S) → ∀ d : Fin r → LL,
      Phi W T₂ c ζ rep d ∈ Formalism.MainNotions.DeltaInvariantLattices.FilC (PD := PD) T₂ τ (-i) → d = 0)
    (hUPc : ∀ τ ζ, Pt c ζ τ → up τ = true →
      r ≤ finrank LL ((Formalism.MainNotions.DeltaInvariantLattices.FilC (PD := PD) T₂ τ (b τ)).comap (Phi W T₂ c ζ rep)) + m)
    (hDN : ∀ τ ζ, Pt c ζ τ → up τ = false →
      finrank LL ((Formalism.MainNotions.DeltaInvariantLattices.FilC (PD := PD) T₂ τ (-(b τ : ℤ) + 1)).comap (Phi W T₂ c ζ rep)) ≤ m)
    (hDNall : ∀ τ ζ, Pt c ζ τ → up τ = false → ∀ d : Fin r → LL,
      Phi W T₂ c ζ rep d ∈ Formalism.MainNotions.DeltaInvariantLattices.FilC (PD := PD) T₂ τ (-((b τ : ℤ) + S))) :
    FirstPropositionFrame W F Pt π' Eπ h' M c S η m up b β := by sorry
