-- Prove2me | Theorems.hex_51.hex_74.Thm_GlobalTheory_EigLatSpan_baseChange_basis
-- name    : GlobalTheory.EigLatSpan.baseChange_basis
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:57:57.770828+00:00
-- url     : https://prove2.me/theorems/51747a70-e997-5565-b00f-97c2e0995104
-- title:
--   Eig Lat Span: base Change basis
-- statement:
--   The Eig Lat Span construction uses the base Change basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompletedEigenLatticeLeSpanIntegralFrame.lean#L40-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompletedEigenLatticeLeSpanIntegralFrame.lean#L40-L111

import Mathlib
import Definitions.hex_48.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameCoord
import Definitions.hex_6f.hex_59.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IntegralOf
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLetterIntegralInIntegralEigenbasis
import Definitions.hex_40.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedEigenLatticeLeSpanIntegralFrame
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.Frames
open Limits MonObj
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.EigLatSpan
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}

theorem GlobalTheory.EigLatSpan.baseChange_basis {K : Type} [Field K] [NumberField K] (B : GlobalTheory.CM.PAT H (Sp (𝓞 K))) (t₀ : SAB H (Sp K))
    (m2 : SABMap t₀ B.t (spMap (algebraMap (𝓞 K) K))) (F : GlobalTheory.CM.GenFib B.pol) {L : Type} [Field L] (iK : K →+* L)
    (t' : SAB H (Sp L)) (n' : SABMap t' t₀ (spMap iK)) :
    ∃ e : Fin F.P₀.g → (epsR L ⟶ t'.G), IsLieBasis e ∧
      ∀ (d : Fin F.P₀.g → K) (w : epsR K ⟶ F.P₀.A) (z : epsR L ⟶ t'.G), IsLieComb d F.v w →
        z.left ≫ n'.φ ≫ m2.φ = spMap (Formalism.L2.Pj.dualMap iK) ≫ w.left ≫ F.φ → IsLieComb (fun k => iK (d k)) e z := by sorry
