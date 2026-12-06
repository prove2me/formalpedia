-- Prove2me | Theorems.hex_b6.hex_59.Thm_GlobalTheory_CyclicLattice_exists_smul_mem_span_of_linearIndependent
-- name    : GlobalTheory.CyclicLattice.exists_smul_mem_span_of_linearIndependent
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T18:55:10.582763+00:00
-- url     : https://prove2.me/theorems/b659d9b7-e038-50a7-8035-d0822af0a174
-- title:
--   Cyclic Lattice: exists smul mem span of linear Independent
-- statement:
--   The Cyclic Lattice construction uses the exists smul mem span of linear Independent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmulMemSpanOrbitOfNumberFieldLattice.lean#L68-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmulMemSpanOrbitOfNumberFieldLattice.lean#L68-L91

import Mathlib
import Definitions.hex_14.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearIndependentIteratesOfLinearIndepende
import Definitions.hex_3f.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowLinearIndependentOfIsFractionRing
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_6f.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmulMemSpanOrbitOfNumberFieldLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
open scoped Matrix
open GlobalTheory GlobalTheory.CyclicLattice

theorem GlobalTheory.CyclicLattice.exists_smul_mem_span_of_linearIndependent {R M : Type} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] {r : ℕ} (b : Module.Basis (Fin r) R M) (w : Fin r → M)
    (hw : LinearIndependent R w) :
    ∃ c : R, c ≠ 0 ∧ ∀ t : M, c • t ∈ Submodule.span R (Set.range w) := by sorry
