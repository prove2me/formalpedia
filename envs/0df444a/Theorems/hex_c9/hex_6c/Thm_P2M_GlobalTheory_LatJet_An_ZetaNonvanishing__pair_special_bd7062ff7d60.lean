-- Prove2me | Theorems.hex_c9.hex_6c.Thm_P2M_GlobalTheory_LatJet_An_ZetaNonvanishing__pair_special_bd7062ff7d60
-- name    : P2M_GlobalTheory_LatJet_An_ZetaNonvanishing__pair_special_bd7062ff7d60
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T10:32:49.170372+00:00
-- url     : https://prove2.me/theorems/c96cb1bb-81fc-5220-9684-83bc80362484
-- title:
--   P2 M Global Theory Lat Jet An Zeta Nonvanishing  pair special bd7062ff7d60: P2 M Global Theory Lat Jet An Zeta Nonvanishing  pair special bd7062ff7d60
-- statement:
--   The P2 M Global Theory Lat Jet An Zeta Nonvanishing  pair special bd7062ff7d60 construction uses the P2 M Global Theory Lat Jet An Zeta Nonvanishing  pair special bd7062ff7d60 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetZetaOfDeRham.lean#L41-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetZetaOfDeRham.lean#L41-L47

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
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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

theorem P2M_GlobalTheory_LatJet_An_ZetaNonvanishing__pair_special_bd7062ff7d60 {L : Set E} (T : CxPt 𝔠 φ L) {ε : ℤˣ} {P : T.U.u.Λ →+ HdR T.X.A} (hP : IsPeriodMap ε T.U.u P)
    (c d : T.U.u.Λ →₀ ℂ) : T.ψ (Finsupp.linearCombination ℂ P c) (Finsupp.linearCombination ℂ P d) =
      ((ε : ℤ) : ℂ) * Real.pi * ∑ a, T.U.h (T.U.e a) * (hol _ c a * ahol _ d a - ahol _ c a * hol _ d a) := by sorry

alias «GlobalTheory».«LatJet».«An».«ZetaNonvanishing₂».«pair_special» := P2M_GlobalTheory_LatJet_An_ZetaNonvanishing__pair_special_bd7062ff7d60
