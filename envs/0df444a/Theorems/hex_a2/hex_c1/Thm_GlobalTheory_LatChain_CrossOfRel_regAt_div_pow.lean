-- Prove2me | Theorems.hex_a2.hex_c1.Thm_GlobalTheory_LatChain_CrossOfRel_regAt_div_pow
-- name    : GlobalTheory.LatChain.CrossOfRel.regAt_div_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:26:16.723288+00:00
-- url     : https://prove2.me/theorems/a2c1f22d-bb87-56d7-a7d4-6bc41ac82cd5
-- title:
--   Cross Of Rel: reg At div pow
-- statement:
--   The Cross Of Rel construction uses the reg At div pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoverIntegralMatrixConjugation.lean#L33-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoverIntegralMatrixConjugation.lean#L33-L50

import Mathlib
import Definitions.hex_aa.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriModOfBlockTriangular
import Definitions.hex_dc.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FramesModPGenericOpen
import Definitions.hex_19.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodReductionExtendsRegular
import Definitions.hex_52.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverMapGenericPointSpecializes
import Definitions.hex_e8.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoverIntegralMatrixConjugation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.TrivFlag GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.TrueCx GlobalTheory.ConstLat GlobalTheory.LatChain Filter Topology
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LatChain GlobalTheory.LatChain.CrossOfRel
open GlobalTheory.FrameGlue.ModPTest
variable {F : Type} [Field F] [NumberField F] {Y : Var F}

theorem GlobalTheory.LatChain.CrossOfRel.regAt_div_pow (V : Cover Y) {p : ℕ} (hp : p.Prime) (k : ℕ) (W : Y.X.Opens) (hW : genericPoint Y.X ∈ W)
    (U : V.X.Opens) (f : V.X.functionField) (h₁ : ∀ z : V.G, V.j z ∈ U → RegAt (V.j z) f)
    (h₂ : ∀ v : HeightOneSpectrum (𝓞 F), resP v = p → ∀ (e : TrueGeo.Ext v) (y : AlgPt Y), below y.1 ∈ W →
      ∀ (z : Sp (AlgebraicClosure F) ⟶ V.G) (yt : Sp e.O ⟶ V.X), z ≫ V.π = y.1 → spMap e.O.subtype ≫ yt = z ≫ V.j →
        ⊤ ≤ yt ⁻¹ᵁ U → e.w (valAt (z ≫ V.j) f) ≤ e.w (p : AlgebraicClosure F) ^ k)
    (x : V.X) (hx : x ∈ U) (hxp : Ov p x) : RegAt x (f / (p : V.X.functionField) ^ k) := by sorry
