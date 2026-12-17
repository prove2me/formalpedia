-- Prove2me | Theorems.hex_64.hex_b3.Thm_GlobalTheory_CuspDescent_descent
-- name    : GlobalTheory.CuspDescent.descent
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:55:12.048678+00:00
-- url     : https://prove2.me/theorems/64b30779-e0e6-5512-b433-880d2b4fe82d
-- title:
--   Cusp Descent: descent
-- statement:
--   The Cusp Descent construction uses the descent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HolomorphicSectionsSpanLe.lean#L81-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HolomorphicSectionsSpanLe.lean#L81-L135

import Mathlib
import Definitions.hex_1c.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IntFormsSubset
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_6a.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemCuspFormsAllEmbeddingsOfInclusionReading
import Definitions.hex_91.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanAutomorphismConjugatesOfNumberFieldIndependeStatement
import Definitions.hex_6f.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HolomorphicSectionsSpanLe
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj GlobalTheory.CoverRead GlobalTheory.Member GlobalTheory.CompRat GlobalTheory.FinalJoin
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.CuspDescent
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {r : ℕ}

theorem GlobalTheory.CuspDescent.descent (hf : 1 < Module.finrank ℚ E / 2) {σ : c.F →+* ℂ} (U : Unf Xo c σ r) (hU : IsUnf U)
    {a : (E →+* ℂ) × ℕ → ℕ} {n : ℕ} (hd : Dom a n) (N : ℕ)
    (hI : ∀ (m : ℕ) (b : Fin m → Rul Xo c), (∀ i, b i ∈ sec Xo c ((N + 1) • a) ((N + 1) * n)) →
      LinearIndependent c.F b → LinearIndependent ℂ fun i => rdU U (b i))
    (hspan : holSub0 U.X (laU U ((N + 1) • a) ((N + 1) * n)) ≤ Submodule.span ℂ (rdU U ''
      {g | g ∈ sec Xo c ((N + 1) • a) ((N + 1) * n) ∧ rdU U g ∈ holSub0 U.X (laU U ((N + 1) • a) ((N + 1) * n))})) :
    holSub0 U.X (laU U a n) ⊓ Submodule.span ℂ (rdU U '' (sec Xo c a n : Set (Rul Xo c))) ≤
      Submodule.span ℂ (rdU U '' {f | f ∈ sec Xo c a n ∧ rdU U f ∈ holSub0 U.X (laU U a n)}) := by sorry
