-- Prove2me | Theorems.hex_83.hex_b4.Thm_GlobalTheory_T_heckeUOperator_rational_invertible_ramifiedForms
-- name    : GlobalTheory.T.heckeUOperator_rational_invertible_ramifiedForms
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:33:24.558925+00:00
-- url     : https://prove2.me/theorems/83b42a3c-1e92-5536-b2d6-1a8a550580e7
-- title:
--   T: hecke UOperator rational invertible ramified Forms
-- statement:
--   The T construction uses the hecke UOperator rational invertible ramified Forms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeUOperatorRationalInvertibleRamifiedFormsStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeUOperatorRationalInvertibleRamifiedFormsStatement.lean#L8-L9

import Mathlib
import Definitions.hex_8b.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeUOperatorRationalInvertibleRamifiedForms
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_65.hex_98.Def_Formalism_LocalToGlobal_HermitianColumns_SymAll
import Definitions.hex_34.hex_27.Def_Formalism_LocalToGlobal_GroupLattices_DownNaturalLevelZero
import Definitions.hex_69.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeUOperatorRationalInvertibleRamifiedFormsStatement
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_15.hex_de.Thm_GlobalTheory_PtTie_PtTieF_base
import Theorems.hex_56.hex_45.Thm_GlobalTheory_PtTie_SecTieF_base

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top NumberField IsDedekindDomain
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.heckeUOperator_rational_invertible_ramifiedForms : ∀ (X : Stages), Nonempty (PreX X.B.toPre) → ∀ (H : Formalism.L2.Herm.ColsHermS X.toD7) (T : ∀ u, Formalism.L2.Forms.Forms0 X.toD7 u), (∀ u, Formalism.L2.Forms.Joint0 H.base.lev0 u (T u)) → (∀ u i v h x, ∃ r : X.B.LL, X.B.embLL r = (T u).gl.psi0 i v h x) → ∀ u (w : X.toD7.what₂.places.Pl), X.toD7.what₂.places.resChar w = (X.toD7.mem u).A.T → ∃ n : ℕ, n ≠ 0 ∧ (∀ x ∈ DV.MramL X.toD7 u, X.toD7.nuIn u (n • x) ∈ LT.Nlam X.toD7 u w) ∧ ∀ x, X.toD7.nuIn u x ∈ LT.Nlam X.toD7 u w → InLoc (X.toD7.plEq w) (DV.MramL X.toD7 u) (n • x) := by sorry
