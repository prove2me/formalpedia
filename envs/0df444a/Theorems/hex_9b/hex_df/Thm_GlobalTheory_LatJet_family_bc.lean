-- Prove2me | Theorems.hex_9b.hex_df.Thm_GlobalTheory_LatJet_family_bc
-- name    : GlobalTheory.LatJet.family_bc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:46:22.636912+00:00
-- url     : https://prove2.me/theorems/9bdfbbc8-3c77-5baa-9206-a09bc35eb9bd
-- title:
--   Lat Jet: family bc
-- statement:
--   The Lat Jet construction uses the family bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetBaseChangeOfDeformation.lean#L29-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetBaseChangeOfDeformation.lean#L29-L52

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
import Definitions.hex_28.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetRingComplexEmbeddingStatement
import Definitions.hex_fb.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetFamilyPullbackFirstStatement
import Definitions.hex_87.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetFamilyPullbackSecondStatement
import Definitions.hex_60.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetBaseChangeOfDeformation
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult DividedPowers GlobalTheory.LatJet
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LatJet

theorem GlobalTheory.LatJet.family_bc (H : GlobalTheory.Published.AbelianDeRham) {F : Type} [Field F] [NumberField F] {𝔠 : FracId F}
    {R R' : Type} [CommRing R] [CommRing R'] (σ : R →+* R') {I : Type} [Fintype I] {n : ℕ}
    (J : JetRing R I n) (J' : JetRing R' I n) {X₀ : Obj F 𝔠 (Sp R)} {δ₀ : X₀.DetGen}
    {N : I → Module.End R (HdR X₀.A)} (Y : Family J X₀ δ₀ N) {X₁ : Obj F 𝔠 (Sp R')} {δ₁ : X₁.DetGen}
    {N₁ : I → Module.End R' (HdR X₁.A)} {p : X₁.A.left ⟶ X₀.A.left} (hp : X₁.IsPullBy X₀ (spMap σ) p)
    (m : GrpMor (dp0 R) (𝟙 _) X₀.A (dp0 R') (𝟙 _) X₁.A σ (spMap σ) p) (hδ : Obj.DetCorr σ p δ₀.1 δ₁.1)
    (hN : ∀ i x₀ x, m.Corr x₀ x → m.Corr (N i x₀) (N₁ i x)) (τ : J.B →+* J'.B)
    (hτ : ∀ x ν, J'.b.repr (τ x) ν = σ (J.b.repr x ν)) (hτdp : IsDPMorphism J.κ J'.κ τ) :
    ∃ (Y' : Family J' X₁ δ₁ N₁) (q : Y'.X'.A.left ⟶ Y.X'.A.left),
      Y'.X'.IsPullBy Y.X' (spMap τ) q ∧ Obj.DetCorr τ q Y.δ'.1 Y'.δ'.1 := by sorry
