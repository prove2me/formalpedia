-- Prove2me | Theorems.hex_d5.hex_89.Thm_GlobalTheory_FlagZ_flagPt_eq_comp_cell
-- name    : GlobalTheory.FlagZ.flagPt_eq_comp_cell
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:25:09.209479+00:00
-- url     : https://prove2.me/theorems/d5893b41-5a0f-5d58-8711-7d7e368c27de
-- title:
--   Flag Z: flag Pt eq comp cell
-- statement:
--   The Flag Z construction uses the flag Pt eq comp cell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NormSqColGrLineOfOrthogonal.lean#L393-L408
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NormSqColGrLineOfOrthogonal.lean#L393-L408

import Mathlib
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_f5.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenericPointAsIdeal
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_5a.hex_55.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_FlatImageOfOverFractionFieldOfValuationRing
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_7c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_MulConjTransposeEqOneOfOrthonormal
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.CechPic
open GlobalTheory GlobalTheory.FlagZ
variable {ι κ : Type} [Fintype ι] [Finite κ] {N : ℕ} (a : κ → ι) (l : κ → Fin (N + 1)) {A : Type} [CommRing A]

theorem GlobalTheory.FlagZ.flagPt_eq_comp_cell (w : ι → Equiv.Perm (Fin N)) (L b : ι → GL (Fin N) A)
    (hL : ∀ τ i j, ¬ Below a l τ (w τ i) j → (L τ).1 i j = (1 : Matrix _ _ A) (w τ i) j)
    (hb : ∀ τ i j, Below a l τ i j → (b τ).1 i j = 0) :
    flagPt a l (L * b) = spMap (MvPolynomial.eval₂Hom (Int.castRingHom A)
      fun x : CellVar a l => (L x.1.1).1 ((w x.1.1).symm x.1.2.1) x.1.2.2) ≫ cell a l w := by sorry
