-- Prove2me | Theorems.hex_7d.hex_fd.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_FiniteCovolume_isLattice_stdLattice_53a5bf7d5ca4
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_FiniteCovolume_isLattice_stdLattice_53a5bf7d5ca4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:43:13.343799+00:00
-- url     : https://prove2.me/theorems/7dfd412c-f899-506f-bd69-1a47c95b7275
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Finite Covolume is Lattice std Lattice 53a5bf7d5ca4: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Finite Covolu
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Finite Covolume is Lattice std Lattice 53a5bf7d5ca4 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Finite Covolume is Lattice std Lattice 53a5bf7d5ca4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/IsClosedUnitaryOfComplex.lean#L428-L433
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/IsClosedUnitaryOfComplex.lean#L428-L433

import Mathlib
import Definitions.hex_0a.hex_ec.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_StrongApproximation_SAOpenStatement
import Definitions.hex_ef.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_IsClosedUnitaryOfComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.FiniteCovolume
open NumberField Matrix MeasureTheory
open scoped ENNReal ComplexOrder TensorProduct
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_FiniteCovolume_isLattice_stdLattice_53a5bf7d5ca4 : IsLattice (stdLattice E N) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«FiniteCovolume».«isLattice_stdLattice» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_FiniteCovolume_isLattice_stdLattice_53a5bf7d5ca4
