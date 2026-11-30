-- Prove2me | Theorems.hex_8d.hex_47.Thm_PositivityTheory_Xgn_A_ha_lattice_dvr_of_height_one
-- name    : PositivityTheory.Xgn.A_ha_lattice.dvr_of_height_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:56:21.14836+00:00
-- url     : https://prove2.me/theorems/8d476921-8825-55fa-9aa3-228e4388e187
-- title:
--   A ha lattice: dvr of height one
-- statement:
--   The A ha lattice construction uses the dvr of height one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/XHaLattice.lean#L10-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/XHaLattice.lean#L10-L28

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_f5.hex_18.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsUniformDenominator
import Definitions.hex_98.hex_1e.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XTestptExists
import Definitions.hex_7f.hex_c7.Def_GroundTheory_ArithmeticGeometry_ToricVarieties_KrullDomain
import Definitions.hex_ed.hex_2e.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XHaLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_ha_lattice

theorem PositivityTheory.Xgn.A_ha_lattice.dvr_of_height_one {A S : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    (q : Ideal A) [q.IsPrime] (h1 : q.height = 1) [CommRing S] [IsDomain S] [Algebra A S]
    [IsLocalization.AtPrime S q] : IsDiscreteValuationRing S := by sorry
