-- Prove2me | Theorems.hex_a7.hex_61.Thm_GlobalTheory_ExpTan_core
-- name    : GlobalTheory.ExpTan.core
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T10:53:00.721257+00:00
-- url     : https://prove2.me/theorems/a7610087-f4d3-5726-8bb2-6ded25c0a19d
-- title:
--   Exp Tan: core
-- statement:
--   The Exp Tan construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/TorusExtExponentialDerivativeBijectiveTangent.lean#L181-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/TorusExtExponentialDerivativeBijectiveTangent.lean#L181-L265

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_48.hex_af.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRepresents
import Definitions.hex_88.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsDerivAtOfSurjective
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusExtExponentialDerivativeBijectiveTangent
import Theorems.hex_42.hex_c4.Thm_GlobalTheory_ConstTan_IsJet_add
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ExpTan
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.HolHom GlobalTheory.TorusModel GlobalTheory.ArcQ
variable {D : DegPre ℂ} {y : Sp ℂ ⟶ Sp ℂ} {g : ℕ}
variable {H : Over (Sp ℂ)} [GrpObj H] {Φ : ∀ T, (T ⟶ H) ≃ GtPt D T} {e : (Fin g → ℂ) → (Over.mk y ⟶ H)}

theorem GlobalTheory.ExpTan.core (hG : GlobalFnsSt) (hy : y = 𝟙 _) (ex : (Fin g → ℂ) → GtPt D (Over.mk y))
    (add : ∀ z z', (ex z).IsAdd (ex z') (ex (z + z'))) (onto : Function.Surjective ex)
    (hb : IsHolTo Set.univ (fun z => (show Sp ℂ ⟶ _ from (ex z).b.left)))
    (hs : ∀ x j, DifferentiableOn ℂ (fun z => coordVal (ex z) x j)
      {z | ⊤ ≤ LB.wchart D.P.L (DegPre.gtφT D _ (ex z).b x) j})
    (ker : {z | (ex z).IsZero}.Countable) :
    (∀ ν, GtTanR ν → ∃! z₀, IsJet ex ν z₀) ∧ (∀ z₀, ∃! ν, IsJet ex ν z₀) ∧ (∀ ν z₀, IsJet ex ν z₀ → GtTanR ν) ∧
      ∀ (m : ℕ) (cf : Fin m → ℂ) (v : Fin m → GtPt D (epsR ℂ)) (z : Fin m → (Fin g → ℂ)) ν,
        (∀ i, IsJet ex (v i) (z i)) → (GtComb cf v ν ↔ IsJet ex ν (∑ i, cf i • z i)) := by sorry
