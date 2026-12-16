-- Prove2me | Theorems.hex_a4.hex_b5.Thm_GlobalTheory_ShFam_Hor_PerBasis_exists_indep
-- name    : GlobalTheory.ShFam.Hor.PerBasis.exists_indep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:25:54.248983+00:00
-- url     : https://prove2.me/theorems/a4b5c8e0-9390-5c65-bc28-826a106dddac
-- title:
--   Per Basis: exists indep
-- statement:
--   The Per Basis construction uses the exists indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHermitianPeriodLatticeBasisSameSignature.lean#L23-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHermitianPeriodLatticeBasisSameSignature.lean#L23-L49

import Mathlib
import Definitions.hex_59.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PerValNeZero
import Definitions.hex_5e.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EmbRtSq
import Definitions.hex_3a.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHermitianPeriodLatticeBasisSameSignature
import Theorems.hex_98.hex_94.Thm_GlobalTheory_UT_MixedConv_exists_indep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor
open scoped Matrix CategoryTheory.Obj Topology
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.PerBasis

theorem GlobalTheory.ShFam.Hor.PerBasis.exists_indep {E : Type} [Field E] [NumberField E] (M : Type) [AddCommGroup M] [Module (𝓞 E) M]
    [Module.Finite (𝓞 E) M] (J : Type) [Fintype J] (hJ : Fintype.card J = Module.finrank (𝓞 E) M) :
    ∃ x : J → M, LinearIndependent (𝓞 E) x ∧
      ∀ v, ∃ n : ℕ, n ≠ 0 ∧ n • v ∈ Submodule.span (𝓞 E) (Set.range x) := by sorry
