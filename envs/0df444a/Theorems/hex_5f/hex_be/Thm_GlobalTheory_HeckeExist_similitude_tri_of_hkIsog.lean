-- Prove2me | Theorems.hex_5f.hex_be.Thm_GlobalTheory_HeckeExist_similitude_tri_of_hkIsog
-- name    : GlobalTheory.HeckeExist.similitude_tri_of_hkIsog
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:37:29.271831+00:00
-- url     : https://prove2.me/theorems/5fbe20e3-9480-5273-96ac-fe911d043746
-- title:
--   Hecke Exist: similitude tri of hk Isog
-- statement:
--   The Hecke Exist construction uses the similitude tri of hk Isog property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsHeckeKernelCosetFramedPoint.lean#L36-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsHeckeKernelCosetFramedPoint.lean#L36-L110

import Mathlib
import Definitions.hex_50.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckePointEqUnipotentFrameChangeCosetRepStatement
import Definitions.hex_aa.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSimilitudeTriangularPeriodsOfHeckePoint
import Definitions.hex_35.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointBaseChangeUniqueReflIff
import Definitions.hex_72.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyTransferEquiv
import Definitions.hex_66.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_HalfDepthValuations
import Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_HkSupSizedOfHkSup
import Definitions.hex_70.hex_09.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SplitLinearModelNorm
import Definitions.hex_85.hex_84.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_UnramifiedCharacter
import Definitions.hex_85.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HeckePrimeDetection
import Definitions.hex_7d.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHeckeKernelCosetFramedPoint
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm
import Theorems.hex_64.hex_61.Thm_Formalism_MainNotions_OnePlaceEstimates_GapAndSizeRange_toC
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_CartanTrace_herm
import Theorems.hex_d0.hex_b4.Thm_GlobalTheory_HeckeParts_LocRep_mult
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.L2.Pj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open NumberField
set_option autoImplicit false
open GlobalTheory GlobalTheory.HeckeExist
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
attribute [local instance] GlobalTheory.HeckeEx.fieldCAt GlobalTheory.HeckeEx.algClosedCAt
set_option maxHeartbeats 1000000

theorem GlobalTheory.HeckeExist.similitude_tri_of_hkIsog {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H}
    {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ} (U : Unf Xo c σ r) (hU : IsUnf U)
    (P : Ideal (𝓞 E)) (p m : ℕ) (hP : GlobalTheory.IndefiniteRowSideFullHecke.HeckePrimeDetection.IsHeckePrime l P p) (k k' : U.Comp) (x : (U.X k).dom)
    (x' : (U.X k').dom) (C : Subgroup (Over.mk (U.un k x).x ⟶ Xo.univ.t.G)) (z : FrPt Xo c (CAt σ))
    (t : Ix Dw → (CAt σ)ˣ) (hK : Xo.univ.t.HeckeKer (Over.mk (U.un k x).x) Dw P p m C)
    (ψ : pullback Xo.univ.t.G.hom (U.un k x).x ⟶ pullback Xo.univ.t.G.hom z.x)
    (ψp : (Over.mk (U.un k x).x ⟶ Xo.univ.t.G) →* (Over.mk z.x ⟶ Xo.univ.t.G))
    (hI : IsHkIsog p (U.un k x).x z.x C ψ ψp)
    (hL : ∀ τ j, IsLieImageH p ψ ((U.un k x).u τ j) (z.u τ j)) (hB : FrBor t (U.un k' x') z) :
    ∃ (gam : (U.X k).Λ →ₗ[𝓞 E] (U.X k').Λ) (A : (E →+* ℂ) → ℕ → ℕ → ℂ),
      (∀ u v : (U.X k).Λ, Algebra.trace ℚ E (-(U.X k').ξ0 * herm (U.X k').Gm (gam u : Fin r → E) (gam v : Fin r → E)) =
        (p : ℚ) ^ 2 * Algebra.trace ℚ E (-(U.X k).ξ0 * herm (U.X k).Gm (u : Fin r → E) (v : Fin r → E))) ∧
      (∀ w : (U.X k').Λ, ∃ v, gam v = (p ^ 2) • w) ∧ (∀ τ i j, j < i → A τ i j = 0) ∧
      (∀ τ, ∀ n < Dw.mult τ, ∀ v : (U.X k).Λ, perFr (U.X k') x'.1 (gam v : Fin r → E) (relab c σ τ) n =
        p * ∑ j ∈ Finset.range (Dw.mult τ), A τ n j * perFr (U.X k) x.1 (v : Fin r → E) (relab c σ τ) j) ∧
      ∀ τ (n : Fin (Dw.mult τ)), A τ n n = toC (t (some ⟨τ, n⟩) : CAt σ) := by sorry
