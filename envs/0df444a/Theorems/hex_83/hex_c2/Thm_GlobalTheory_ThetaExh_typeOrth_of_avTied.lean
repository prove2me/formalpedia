-- Prove2me | Theorems.hex_83.hex_c2.Thm_GlobalTheory_ThetaExh_typeOrth_of_avTied
-- name    : GlobalTheory.ThetaExh.typeOrth_of_avTied
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:59:56.375975+00:00
-- url     : https://prove2.me/theorems/83c2efc7-e7d2-5b8e-b692-150a2cafbe60
-- title:
--   Theta Exh: type Orth of av Tied
-- statement:
--   The Theta Exh construction uses the type Orth of av Tied property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TypeOrthOfAvTied.lean#L333-L357
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TypeOrthOfAvTied.lean#L333-L357

import Mathlib
import Definitions.hex_44.hex_87.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BlockSplitAll
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_5b.hex_86.Def_Formalism_LocalToGlobal_GaloisLevelStructure_Checks
import Definitions.hex_d4.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TypeOrthOfAvTied
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.RowTie GlobalTheory.SplitRead
open GlobalTheory GlobalTheory.ThetaExh

theorem GlobalTheory.ThetaExh.typeOrth_of_avTied : ∀ (D : D7) (M : Formalism.L2.MtFam D) (V : Formalism.L2.AVTied D M) (i : D.nd.Loc) (B : (Formalism.AUTREP.GAf D.host.E D.R.nV → (M.loc i).wt.W) →ₗ⋆[ℂ] (Formalism.AUTREP.GAf D.host.E D.R.nV → (M.loc i).wt.W) →ₗ[ℂ] ℂ), (∀ f ∈ Formalism.L2.NG.AFall D.host.E D.R.nV (M.loc i).wt.ρ, ∀ f' ∈ Formalism.L2.NG.AFall D.host.E D.R.nV (M.loc i).wt.ρ, B f f' = starRingEnd ℂ (B f' f) ∧ (f ≠ 0 → 0 < (B f f).re) ∧ ∀ h, B (Formalism.L2.NG.rt D.host.E D.R.nV h f) (Formalism.L2.NG.rt D.host.E D.R.nV h f') = B f f') → (∀ x y, inner ℂ x y = B ((M.loc i).real x) ((M.loc i).real y)) → (∀ N : ℕ, 0 < N → FiniteDimensional ℂ ↥(Submodule.span ℂ {f | f ∈ Formalism.L2.NG.AFall D.host.E D.R.nV (M.loc i).wt.ρ ∧ ∀ κ, Formalism.L2.NG.Cong D.host.E D.R.nV N κ → ∀ g, f (g * κ) = f g})) → GlobalTheory.ThetaExh.TypeOrth D.nd D.naut i := by sorry
