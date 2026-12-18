-- Prove2me | Theorems.hex_57.hex_2a.Thm_GlobalTheory_ChainParts_LatPart_isLatPres_part
-- name    : GlobalTheory.ChainParts.LatPart.isLatPres_part
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-17T23:46:52.985719+00:00
-- url     : https://prove2.me/theorems/572a39eb-836f-551d-8068-f5f068f795cb
-- title:
--   Lat Part: is Lat Pres part
-- statement:
--   The Lat Part construction uses the is Lat Pres part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VerticalModelBasisEmbeddingDecomp.lean#L87-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VerticalModelBasisEmbeddingDecomp.lean#L87-L135

import Mathlib
import Definitions.hex_a9.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBaseEqChain
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_1c.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoRestrictPushforwardUnit
import Definitions.hex_44.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EAComm
import Definitions.hex_d1.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameLocal
import Definitions.hex_21.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeUniquenessOfCovering
import Definitions.hex_db.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalModelBasisEmbeddingDecomp
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_35.hex_d4.Thm_GlobalTheory_WeightGen_HasGen_iso
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison GlobalTheory.ChainPts
open GlobalTheory.ChainParts
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ChainParts GlobalTheory.ChainParts.LatPart
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}

theorem GlobalTheory.ChainParts.LatPart.isLatPres_part (Z : LocM.Mdl Y i₀) {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {B : Vert.Model O} {h : B.X ⟶ Z.X} {a₀ : Fin Z.m} (ha : ((h ⁻¹ᵁ (Z.U a₀).1 : B.X.Opens) : Set B.X).Nonempty)
    {Λ : Type} [CommRing Λ] (P : EPres B Λ) {m m' : ℕ} (hr : P.r = m) {x : Fin m → Letter Dw} {d : Bool}
    (s : ∀ a : Fin Z.m, Fin m → Γ(P.E'.V, h ⁻¹ᵁ (Z.U a).1)) (h₁ : IsLat Z h x d d P.E'.V s)
    (h₂ : IsLat Z h x d (!d) P.E.V fun a i => P.ψ.hom.app _ (s a i)) {n : ℕ} (c : Fin n → Γ(B.X, ⊤)) (b : Fin n → Λ)
    (σ : Fin m' → Fin m) (hσ : Function.Injective σ) (hin : ∀ a k, (eA P.E' c b).app _ (s a (σ k)) = s a (σ k))
    (hout : ∀ a i, i ∉ Set.range σ → (eA P.E' c b).app _ (s a i) = 0) (r : ℕ) vb vb' iso :
    IsLatPres Z h (fun k => x (σ k)) d ⟨r, (partF c b).obj P.E, (partF c b).obj P.E', vb, vb', (partF c b).map P.ψ, iso⟩ := by sorry
