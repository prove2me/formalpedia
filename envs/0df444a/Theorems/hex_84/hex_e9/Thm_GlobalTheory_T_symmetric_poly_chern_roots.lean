-- Prove2me | Theorems.hex_84.hex_e9.Thm_GlobalTheory_T_symmetric_poly_chern_roots
-- name    : GlobalTheory.T.symmetric_poly_chern_roots
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-09T00:38:56.136581+00:00
-- url     : https://prove2.me/theorems/84e97447-492a-5931-9ecf-f4638fa1aab9
-- title:
--   T: symmetric poly chern roots
-- statement:
--   The T construction uses the symmetric poly chern roots property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SymmetricPolyChernRootsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SymmetricPolyChernRootsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_fc.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SymmetricPolyChernRoots
import Mathlib
import Definitions.hex_5a.hex_af.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordProportionality_1c657ce3df292e7e
import Definitions.hex_ef.hex_08.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SymmetricPolyChernRootsStatement
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.symmetric_poly_chern_roots : ∀ (ι : Type) [Fintype ι] (m : ι → ℕ) (S : MvPolynomial (Root m) ℝ), (∀ w : ∀ τ, Equiv.Perm (Fin (m τ)), rename (Equiv.sigmaCongrRight w) S = S) → ∃ R : MvPolynomial (ι × ℕ) ℝ, chernRoots m R = S := by sorry
