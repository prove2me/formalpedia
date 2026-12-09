-- Prove2me | Theorems.hex_49.hex_88.Thm_GlobalTheory_SecJet_jetFun_apply
-- name    : GlobalTheory.SecJet.jetFun_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T17:44:19.910184+00:00
-- url     : https://prove2.me/theorems/49884034-43f3-593d-8e79-574c49b13d87
-- title:
--   Sec Jet: jet Fun apply
-- statement:
--   The Sec Jet construction uses the jet Fun apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffTopMonEqZero.lean#L100-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffTopMonEqZero.lean#L100-L103

import Mathlib
import Definitions.hex_57.hex_ed.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsThetaMeanSquareNorm_a4389dd56d14ec00
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.SecJet

theorem GlobalTheory.SecJet.jetFun_apply {K : Type} [Field K] {G : Over (Sp K)} [GrpObj G] (y : epsR K ⟶ G) {L : LB G.left} (i₀ : L.ι)
    (c₀ : K) {r : ℕ} (b : Fin r → L.Sec) (i : ℕ) (c : Fin r → K) :
    jetFun y i₀ c₀ b i c = ∑ a, c₀⁻¹ * jetVal y i (L.U i₀) ((b a).f i₀) * c a := by sorry
