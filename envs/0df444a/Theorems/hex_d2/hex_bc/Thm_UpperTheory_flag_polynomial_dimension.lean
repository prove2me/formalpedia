-- Prove2me | Theorems.hex_d2.hex_bc.Thm_UpperTheory_flag_polynomial_dimension
-- name    : UpperTheory.flag_polynomial_dimension
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:28:57.810224+00:00
-- url     : https://prove2.me/theorems/d2bc74c4-7099-52ff-b128-416c7b07bf5a
-- title:
--   Upper Theory: flag polynomial dimension
-- statement:
--   The Upper Theory construction uses the flag polynomial dimension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/FlagPolynomialDimension.lean#L37-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/FlagPolynomialDimension.lean#L37-L103

import Mathlib
import Definitions.hex_d3.hex_38.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ExistsIsMapToFn
import Definitions.hex_00.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFlagBundleIff
import Definitions.hex_1a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsVarietiesComponentsSmoothGenericFibreStatement
import Definitions.hex_68.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreimageConnectedComponentMem
import Definitions.hex_40.hex_3a.Def_Development_AutomorphicArithmetic_DivisorFrames_FlagPolynomialDimension
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.VB GlobalTheory.TangentOrigin GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.LineNorm GlobalTheory.BcLie GlobalTheory.CovTest GlobalTheory.Mean4O GlobalTheory.Cartier GlobalTheory.TrueCx
open scoped ComplexOrder

theorem UpperTheory.flag_polynomial_dimension :
    ∀ (D : D7) (O : Setup D) (c₀ : O.s.Comp), ∃ (B : Var D.what₂.LL) (ρB : B.X ⟶ gen O.s.T.Z) (f : (O.Φ.C c₀).Y.X ⟶ B.X) (φ : B.Fn →+* (O.Φ.C c₀).Y.Fn), ρB ≫ genStr O.s.T.Z ≫ spMap O.κ.e.toRingHom = B.str ∧ IsOver O.κ.e ρB (O.Φ.C c₀).π f φ ∧ B.dim = GlobalTheory.FlagPoly.dimGr D.what₂.Tau O.N O.j ∧ (∀ (K : Type) [Field K] [IsAlgClosed K] (χ : O.κ.c.F →+* K) (x : Sp K ⟶ B.X), x ≫ ρB ≫ genStr O.s.T.Z = spMap χ → ∀ k : EigFrame O.s.T.Z χ (x ≫ ρB ≫ genι O.s.T.Z), ∃! p : Sp K ⟶ (O.Φ.C c₀).Y.X, p ≫ f = x ∧ (O.Φ.C c₀).Carries p k) := by sorry
