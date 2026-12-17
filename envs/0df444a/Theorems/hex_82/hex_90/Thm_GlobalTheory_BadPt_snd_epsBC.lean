-- Prove2me | Theorems.hex_82.hex_90.Thm_GlobalTheory_BadPt_snd_epsBC
-- name    : GlobalTheory.BadPt.snd_epsBC
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:44:11.364837+00:00
-- url     : https://prove2.me/theorems/82900f70-c86b-5c36-9f8a-f0419d443164
-- title:
--   Bad Pt: snd eps BC
-- statement:
--   The Bad Pt construction uses the snd eps BC property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PdivisibleBaseChangeCharP.lean#L104-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PdivisibleBaseChangeCharP.lean#L104-L117

import Mathlib
import Definitions.hex_b4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLatticesComplete
import Definitions.hex_0b.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigOfOmegaInjectiveOfEqZero
import Definitions.hex_ed.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaBaseChangeBijectiveOfPEqZero
import Definitions.hex_42.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PdivisibleBaseChangeCharP
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry GlobalTheory.TwoSeq GlobalTheory.AbDatum GlobalTheory.DeRham GlobalTheory.AbDual GlobalTheory.ConjSeq GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.BadPt
open GlobalTheory.Cris (dp0)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.BadPt
variable {p : ℕ} {R K : Type} [CommRing R] [CommRing K] [Algebra R K]

theorem GlobalTheory.BadPt.snd_epsBC {B : Type} [CommRing B] [Bialgebra R B] {ψ : B →ₐ[R] DualNumber R}
    (h : ∀ a, (ψ a).fst = Coalgebra.counit a) {δ : Cot R B →ₗ[R] R} (hδ : ∀ a, δ (PDiv.dUnit R a) = (ψ a).snd)
    (y : K ⊗[R] Cot R B) (b : K ⊗[R] B) (hb : PDiv.dUnit K b = PDiv.liftSemi (toBaseChange R K B).cot y) :
    (epsBC K ψ b).snd = LinearMap.liftBaseChange K (Algebra.linearMap R K ∘ₗ δ) y := by sorry
