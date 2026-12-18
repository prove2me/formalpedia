-- Prove2me | Theorems.hex_9d.hex_25.Thm_UpperTheory_regular_at_point_extension
-- name    : UpperTheory.regular_at_point_extension
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T06:55:04.344806+00:00
-- url     : https://prove2.me/theorems/9d255182-3bcd-5fb5-a26f-682ea2bb211a
-- title:
--   Upper Theory: regular at point extension
-- statement:
--   The Upper Theory construction uses the regular at point extension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/RegularAtPointExtension.lean#L42-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/RegularAtPointExtension.lean#L42-L126

import Mathlib
import Definitions.hex_1f.hex_bb.Def_Development_AutomorphicArithmetic_LocalEmbeddings_VertCmp
import Definitions.hex_4a.hex_b1.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsExtPointInvValLtOneOfPoleAtPrime
import Definitions.hex_84.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExtPointSpecializingOutsideBasicOpen
import Definitions.hex_c3.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsZeroOfInvOfNotRegularNormal
import Definitions.hex_ae.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValAtAlgebraMap
import Definitions.hex_c1.hex_4e.Def_Development_AutomorphicArithmetic_DivisorFrames_RegularAtPointExtension
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.Toroidal
open GlobalTheory.VertCmp
open scoped Classical

theorem UpperTheory.regular_at_point_extension :
    ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (F' : Type) [Field F'] [NumberField F'] (ε : F →+* F') (O : ValuationSubring F') [IsDiscreteValuationRing O] (b : 𝓞 F →+* O), IsUp v ε O b → ∀ (T : Vert.Model O), GlobalTheory.IsNormalScheme T.X → ∀ (x : T.X), T.str x = closedPoint O → ∀ (V D : T.X.Opens), x ∈ V → genericPoint T.X ∈ D → ∀ f : T.X.functionField, ¬ RegAt x f → ∃ (e : TrueGeo.Ext v) (zt : Sp e.O ⟶ T.X), ⊤ ≤ zt ⁻¹ᵁ V ∧ (spMap e.O.subtype ≫ zt) ≫ T.str ≫ spMap b = spMap (algebraMap F (AlgebraicClosure F)) ≫ spMap (algebraMap (𝓞 F) F) ∧ below (spMap e.O.subtype ≫ zt) ∈ D ∧ (RegAt (below (spMap e.O.subtype ≫ zt)) f⁻¹ → e.w (valAt (spMap e.O.subtype ≫ zt) f⁻¹) < 1) := by sorry
