-- Prove2me | Theorems.hex_7f.hex_bf.Thm_P2M_GlobalTheory_LatJet_An_ZetaNonvanishing__mem_Fil_fibre_6443f9a1df3c
-- name    : P2M_GlobalTheory_LatJet_An_ZetaNonvanishing__mem_Fil_fibre_6443f9a1df3c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T10:41:26.560014+00:00
-- url     : https://prove2.me/theorems/7fbfc1ec-3b8e-568d-aa26-2ae4a135b690
-- title:
--   P2 M Global Theory Lat Jet An Zeta Nonvanishing  mem Fil fibre 6443f9a1df3c: P2 M Global Theory Lat Jet An Zeta Nonvanishing  mem Fil fibre 6443f9a1df3c
-- statement:
--   The P2 M Global Theory Lat Jet An Zeta Nonvanishing  mem Fil fibre 6443f9a1df3c construction uses the P2 M Global Theory Lat Jet An Zeta Nonvanishing  mem Fil fibre 6443f9a1df3c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetZetaOfDeRham.lean#L136-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetZetaOfDeRham.lean#L136-L142

import Mathlib
import Definitions.hex_87.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_StepsNonvacuous
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_9d.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetDeterminantOfDeRham
import Definitions.hex_52.hex_87.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsValLineLogNormAtIffEmbedding
import Definitions.hex_fb.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetZetaOfDeRham
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.PeriodFamily
open GlobalTheory.LatJet GlobalTheory.LatJet.An GlobalTheory.LatJet.An.Det
open scoped Classical Topology
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LatJet GlobalTheory.LatJet.An GlobalTheory.LatJet.An.ZetaNonvanishing₂
variable {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I] {𝔠 : FracId (FR E)} {φ : I → E →+* ℂ}
variable {n : ℕ} {L : Set E} {T : CxPt 𝔠 φ L} {J : JetRing ℂ I n} {Y : Family J T.X T.δ T.low} {G : Germ Y} {ε : ℤˣ}

theorem P2M_GlobalTheory_LatJet_An_ZetaNonvanishing__mem_Fil_fibre_6443f9a1df3c (H : GlobalTheory.Published.AbelianDeRham) (K : Coord ε G) {z : I → ℂ} (hz : z ∈ K.V) (c : T.U.u.Λ →₀ ℂ) :
    Finsupp.linearCombination ℂ (K.P z) c ∈ Fil (K.X z).A ↔ ∀ a, hol _ c a + K.ζ z (T.U.e a) * ahol _ c a = 0 := by sorry

alias «GlobalTheory».«LatJet».«An».«ZetaNonvanishing₂».«mem_Fil_fibre» := P2M_GlobalTheory_LatJet_An_ZetaNonvanishing__mem_Fil_fibre_6443f9a1df3c
