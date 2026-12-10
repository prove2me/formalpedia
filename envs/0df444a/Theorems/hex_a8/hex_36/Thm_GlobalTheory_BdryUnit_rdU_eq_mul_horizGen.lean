-- Prove2me | Theorems.hex_a8.hex_36.Thm_GlobalTheory_BdryUnit_rdU_eq_mul_horizGen
-- name    : GlobalTheory.BdryUnit.rdU_eq_mul_horizGen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-09T17:48:40.081508+00:00
-- url     : https://prove2.me/theorems/a83692c5-d2c6-5858-a2c2-ca093743b375
-- title:
--   Bdry Unit: rd U eq mul horiz Gen
-- statement:
--   The Bdry Unit construction uses the rd U eq mul horiz Gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantLengthOfReadingHorizontalSection.lean#L219-L314
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantLengthOfReadingHorizontalSection.lean#L219-L314

import Mathlib
import Definitions.hex_38.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEigenBasisSameVec
import Definitions.hex_08.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FramesOnEqModel
import Definitions.hex_79.hex_61.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MemIffConjugateNotMem
import Definitions.hex_fa.hex_68.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ModelBaseTrivModels
import Definitions.hex_a9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocalRingTrivSqZeroExt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_70.hex_de.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsHorizontalGeneratorOfCharts_f0ad16e2bc421ec8
import Definitions.hex_25.hex_47.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactification_bcf75bfa1b1cbe2d
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantLengthOfReadingHorizontalSection
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id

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
open GlobalTheory GlobalTheory.BdryUnit
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open scoped Matrix ComplexConjugate
open AlgebraicGeometry CategoryTheory Limits IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt
  GlobalTheory.FlatCore
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {r : ℕ}

theorem GlobalTheory.BdryUnit.rdU_eq_mul_horizGen {σ : c.F →+* ℂ} (U : Unf Xo c σ r) (hσ : GoodEmb c σ) (hU : IsUnf U) (τ : Psi H)
    {Y : Model Xo c (RingHom.id c.F)} {V : (Xo.XF c).Opens} {sig : GlobalTheory.IndefiniteRowSideFullHecke.FramedFlatCoordinates.Rule Y V τ.1} {f : Rul Xo c}
    (hn : GlobalTheory.IndefiniteRowSideFullHecke.FramedFlatCoordinates.VanishesNowhere sig) (hh : GlobalTheory.IndefiniteRowSideFullHecke.FramedFlatCoordinates.IsHorizontal sig) (hr : Reads Y V τ sig f)
    (k : U.Comp) (hτ : relab c σ τ.1 ∈ (U.X k).Ψ) :
    ∃ a : ℂ, ∀ y : (U.X k).dom, (∀ s, ptF (U.un k y) s ∈ (V : Set (Xo.XF c))) →
      rdU U f k y ≠ 0 ∧ rdU U f k y = a * horizGen ⟨_, hτ⟩ y.1 := by sorry
