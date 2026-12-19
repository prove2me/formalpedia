-- Prove2me | Theorems.hex_bf.hex_46.Thm_GlobalTheory_HtGen_Crit_nefOver_of_genOver
-- name    : GlobalTheory.HtGen.Crit.nefOver_of_genOver
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:32:25.053645+00:00
-- url     : https://prove2.me/theorems/bf46cf31-51ef-5f92-bce0-e088e5f96ba3
-- title:
--   Crit: nef Over of gen Over
-- statement:
--   The Crit construction uses the nef Over of gen Over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NefOverOfGenerated.lean#L47-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NefOverOfGenerated.lean#L47-L160

import Mathlib
import Definitions.hex_d0.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitKOfIsAlgClosed
import Definitions.hex_e6.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumLifts
import Definitions.hex_3a.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ModelFunctionFieldCompatibility
import Definitions.hex_9c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RatIsomOfInducedHermitianBundles
import Definitions.hex_1c.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularSectionOpenCoverStatement
import Definitions.hex_4f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralPointClosureExtensionStatement
import Definitions.hex_6c.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralPointPlaceConditionStatement
import Definitions.hex_cb.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefOverOfGenerated
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.ArInt GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.Mean4O GlobalTheory.LineNorm GlobalTheory.CoverNorm GlobalTheory.VertForm GlobalTheory.HtGen
open Formalism.MainNotions.DIV.Cons (intO)
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HtGen GlobalTheory.HtGen.Crit
variable {F : Type} [Field F] [NumberField F] {Y : Var F}

theorem GlobalTheory.HtGen.Crit.nefOver_of_genOver : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (V : Cover Y) (L : HermLB V.p)
    (f : Y.X → Y.Fn) (a : ∀ σ : F →+* ℂ, Pts Y σ → ℝ)
    (φ : ∀ v : HeightOneSpectrum (𝓞 F), TrueGeo.Ext v → AlgPt Y → ℝ) (l : ℕ),
    Norms V L f a φ → GenOver V f φ l → NefOver L l := by sorry
