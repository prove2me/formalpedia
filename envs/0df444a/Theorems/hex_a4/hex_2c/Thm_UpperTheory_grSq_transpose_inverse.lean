-- Prove2me | Theorems.hex_a4.hex_2c.Thm_UpperTheory_grSq_transpose_inverse
-- name    : UpperTheory.grSq_transpose_inverse
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:24:13.993356+00:00
-- url     : https://prove2.me/theorems/a42ca61b-ef3c-5a0d-ab68-9e4262624382
-- title:
--   Upper Theory: gr Sq transpose inverse
-- statement:
--   The Upper Theory construction uses the gr Sq transpose inverse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/GrSqTransposeInverse.lean#L9-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/GrSqTransposeInverse.lean#L9-L54

import Mathlib
import Definitions.hex_d3.hex_38.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ExistsIsMapToFn
import Definitions.hex_00.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFlagBundleIff
import Definitions.hex_45.hex_9f.Def_Development_AutomorphicArithmetic_DivisorFrames_GrSqTransposeInverse
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix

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

theorem UpperTheory.grSq_transpose_inverse :
    ∀ (m : ℕ) (M : Matrix (Fin m) (Fin m) ℂ), M.PosDef → ∀ i : Fin m, GlobalTheory.GradedNorm.grSq Mᵀ i = GlobalTheory.GradedNorm.grSq M i ∧ GlobalTheory.GradedNorm.grSq ((M⁻¹).submatrix Fin.rev Fin.rev) i = (GlobalTheory.GradedNorm.grSq M i.rev)⁻¹ := by sorry
