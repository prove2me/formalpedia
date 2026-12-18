-- Prove2me | Theorems.hex_5f.hex_44.Thm_GlobalTheory_HTGlueIso_exists_red_form
-- name    : GlobalTheory.HTGlueIso.exists_red_form
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T01:32:02.411484+00:00
-- url     : https://prove2.me/theorems/5f4410ca-ce0c-5398-acb3-997fb77a48f8
-- title:
--   HTGlue Iso: exists red form
-- statement:
--   The HTGlue Iso construction uses the exists red form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CrystalGluedHodgeGraphIsotropicOfDirections.lean#L90-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CrystalGluedHodgeGraphIsotropicOfDirections.lean#L90-L103

import Mathlib
import Definitions.hex_5e.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArtinianRingTsze
import Definitions.hex_28.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupObjectLiftDividedPowers
import Definitions.hex_c5.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHodgeFiltrationIffReductionGluedFilHtObject
import Definitions.hex_f7.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorPairingSkewHodgeLagrangian
import Definitions.hex_e7.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaOfTranslDiff
import Definitions.hex_c5.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystalGluedHodgeGraphIsotropicOfDirections
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.UPel.Sm GlobalTheory.Cris GlobalTheory.DeRham
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HTGlueIso
open GlobalTheory.AbDual
variable {k : Type} [Field k]
variable {d : ℕ}

theorem GlobalTheory.HTGlueIso.exists_red_form (A₀ : Over (Sp k)) [GrpObj A₀] (P : LB (A₀ ⊗ A₀).left) (hP : P.IsLB)
    (φ : Crys (divided₂ (GlobalTheory.FODef.sqZero k (Fin d → k))) (spMap (TrivSqZeroExt.fstHom k k (Fin d → k)).toRingHom) A₀ →ₗ[TrivSqZeroExt k (Fin d → k)]
      Crys (divided₂ (GlobalTheory.FODef.sqZero k (Fin d → k))) (spMap (TrivSqZeroExt.fstHom k k (Fin d → k)).toRingHom) A₀ →ₗ[TrivSqZeroExt k (Fin d → k)]
        TrivSqZeroExt k (Fin d → k))
    (hφ : IsCorrForm (divided₂ (GlobalTheory.FODef.sqZero k (Fin d → k))) (spMap (TrivSqZeroExt.fstHom k k (Fin d → k)).toRingHom)
      A₀ A₀ P φ) :
    ∃ φ₀ : HdR A₀ →ₗ[k] HdR A₀ →ₗ[k] k, IsCorrForm (dp0 k) (𝟙 _) A₀ A₀ P φ₀ ∧
      ∀ x x' y y', (GlobalTheory.Published.GrothendieckMessing.crysRedMor (divided₂ (GlobalTheory.FODef.sqZero k (Fin d → k))) rfl A₀).Corr x x' →
        (GlobalTheory.Published.GrothendieckMessing.crysRedMor (divided₂ (GlobalTheory.FODef.sqZero k (Fin d → k))) rfl A₀).Corr y y' →
        φ₀ x' y' = (φ x y).fst := by sorry
