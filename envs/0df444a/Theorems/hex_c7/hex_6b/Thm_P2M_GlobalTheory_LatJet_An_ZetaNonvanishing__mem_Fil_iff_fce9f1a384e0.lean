-- Prove2me | Theorems.hex_c7.hex_6b.Thm_P2M_GlobalTheory_LatJet_An_ZetaNonvanishing__mem_Fil_iff_fce9f1a384e0
-- name    : P2M_GlobalTheory_LatJet_An_ZetaNonvanishing__mem_Fil_iff_fce9f1a384e0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T09:24:48.025745+00:00
-- url     : https://prove2.me/theorems/c76b1777-8837-56e6-9aa0-3df8c260e120
-- title:
--   P2 M Global Theory Lat Jet An Zeta Nonvanishing  mem Fil iff fce9f1a384e0: P2 M Global Theory Lat Jet An Zeta Nonvanishing  mem Fil iff fce9f1a384e0
-- statement:
--   The P2 M Global Theory Lat Jet An Zeta Nonvanishing  mem Fil iff fce9f1a384e0 construction uses the P2 M Global Theory Lat Jet An Zeta Nonvanishing  mem Fil iff fce9f1a384e0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetZetaOfDeRham.lean#L23-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetZetaOfDeRham.lean#L23-L30

import Mathlib
import Definitions.hex_87.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_StepsNonvacuous
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_9d.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetDeterminantOfDeRham
import Definitions.hex_52.hex_87.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsValLineLogNormAtIffEmbedding
import Definitions.hex_fb.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetZetaOfDeRham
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

theorem P2M_GlobalTheory_LatJet_An_ZetaNonvanishing__mem_Fil_iff_fce9f1a384e0 {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left} {g : ℕ} (u : HolUnif A L g) (H : LieExact A) {x : HdR A}
    {w : Fin g → ℂ} (h : ∃ v, IsLieImage x v ∧ u.IsDiff w v) : x ∈ Fil A ↔ w = 0 := by sorry

alias «GlobalTheory».«LatJet».«An».«ZetaNonvanishing₂».«mem_Fil_iff» := P2M_GlobalTheory_LatJet_An_ZetaNonvanishing__mem_Fil_iff_fce9f1a384e0
