-- Prove2me | Theorems.hex_a2.hex_fa.Thm_GlobalTheory_CyclicLattice_exists_linearIndependent_mulVec_pow
-- name    : GlobalTheory.CyclicLattice.exists_linearIndependent_mulVec_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T18:54:17.913943+00:00
-- url     : https://prove2.me/theorems/a2fabe48-47b2-504e-8d74-1a5b76e0f84e
-- title:
--   Cyclic Lattice: exists linear Independent mul Vec pow
-- statement:
--   The Cyclic Lattice construction uses the exists linear Independent mul Vec pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmulMemSpanOrbitOfNumberFieldLattice.lean#L16-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmulMemSpanOrbitOfNumberFieldLattice.lean#L16-L66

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

theorem GlobalTheory.CyclicLattice.exists_linearIndependent_mulVec_pow {R : Type} [CommRing R] [IsDomain R] {r : ℕ}
    (g : Matrix (Fin r) (Fin r) R) (hg : LinearIndependent R (fun i : Fin r => g ^ (i : ℕ))) :
    ∃ v : Fin r → R, LinearIndependent R (fun i : Fin r => (g ^ (i : ℕ)) *ᵥ v) := by sorry
