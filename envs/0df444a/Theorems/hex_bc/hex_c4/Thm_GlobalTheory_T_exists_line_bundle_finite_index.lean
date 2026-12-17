-- Prove2me | Theorems.hex_bc.hex_c4.Thm_GlobalTheory_T_exists_line_bundle_finite_index
-- name    : GlobalTheory.T.exists_line_bundle_finite_index
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:00:20.457801+00:00
-- url     : https://prove2.me/theorems/bcc46066-3181-51c4-8b37-ed61bff31c08
-- title:
--   T: exists line bundle finite index
-- statement:
--   The T construction uses the exists line bundle finite index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLineBundleFiniteIndexStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLineBundleFiniteIndexStatement.lean#L9-L10

import Mathlib
import Definitions.hex_be.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleFiniteIndex
import Mathlib
import Definitions.hex_39.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HessRelFnB
import Definitions.hex_cb.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleFiniteIndexStatement
import Theorems.hex_ce.hex_c8.Thm_GlobalTheory_MorAlg_IsPull_eqn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.Mean4 GlobalTheory.Mean4O
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_line_bundle_finite_index : ∀ (F : Type) [Field F] [NumberField F] (C : CxSt F) (Y : Var F) (A : Adl C Y) (M : TrueGeo.Model Y) (L : LB M.X) (m : ℕ), 0 < m → LineNorm.Add.GivenBy A.D (eqn A.D) A.lg M L m → ∃ S : Finset Y.Fn, ∀ (V : Cover Y) (ρ : V.X ⟶ M.X), V.j ≫ ρ = V.π ≫ M.j → (∀ a ∈ S, ∃ g : V.G.functionField, g ^ m = V.φ a) → ∃ B : LB V.X, B.IsLB ∧ ∃ r, V.FinInd A B r := by sorry
