-- Prove2me | Theorems.hex_8d.hex_df.Thm_GlobalTheory_LatHt_abs_ht_rootSym_sub_le
-- name    : GlobalTheory.LatHt.abs_ht_rootSym_sub_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:59:30.871237+00:00
-- url     : https://prove2.me/theorems/8ddfbb1c-0e6b-5282-ba69-ba7a1dae248e
-- title:
--   Lat Ht: abs ht root Sym sub le
-- statement:
--   The Lat Ht construction uses the abs ht root Sym sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeComparisonOnPoints.lean#L67-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeComparisonOnPoints.lean#L67-L93

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_d5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ScaleZeroComp
import Definitions.hex_a0.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLogDivPredLeReal
import Definitions.hex_14.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightComparisonLocalGreen
import Definitions.hex_5b.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteSetResidueLogBound
import Definitions.hex_7a.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumValuationLogLeLogDiscriminant
import Definitions.hex_da.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogGreenDifferenceDeterminantLe
import Definitions.hex_08.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeComparisonOnPoints
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Toroidal AlgebraicGeometry CategoryTheory
noncomputable section
open GlobalTheory GlobalTheory.LatHt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c (algebraMap (𝓞 c.F) c.F)}
  {F : Type} [Field F] [NumberField F] {e : F ≃+* c.F} (Y : FlagCpt Z e)

theorem GlobalTheory.LatHt.abs_ht_rootSym_sub_le {C : CxSt F} (h₀ : ∀ (σ : F →+* ℂ) (n : Letter Dw → ℤ), C.Met Y.Y σ (divOf Y n))
    (τ : E →+* ℂ) (i : ℕ) (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) (x : Y.Y.X) :
    |(adlOf Y (fun _ => h₀) (rootSym Dw (ArIn.ind T) none τ i)).ht x -
      (adlOf Y (fun _ => h₀) (rootSym Dw (ArIn.ind ∅) none τ i)).ht x| ≤ ∑ p ∈ T, jump E p := by sorry
