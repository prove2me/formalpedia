-- Prove2me | Theorems.hex_d4.hex_ba.Thm_GlobalTheory_PrimeDivCartier_exists_local_generator
-- name    : GlobalTheory.PrimeDivCartier.exists_local_generator
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:43:20.772575+00:00
-- url     : https://prove2.me/theorems/d4ba8791-2f5e-549f-ae08-60cec3e6d901
-- title:
--   Prime Div Cartier: exists local generator
-- statement:
--   The Prime Div Cartier construction uses the exists local generator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/NadelVanishingPairs/NadelVanishingLemmas/ExistsPrimeCartierDivisor.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/NadelVanishingPairs/NadelVanishingLemmas/ExistsPrimeCartierDivisor.lean#L18-L23

import Mathlib
import Definitions.hex_d8.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLogMult
import Definitions.hex_13.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtCoord
import Definitions.hex_f3.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumOrdSubOneLeOrdWedgeDifferentials
import Definitions.hex_3d.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectionNumberPullbackProportionalOfProporti
import Definitions.hex_c7.hex_ec.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_CartierDivisorMultCharacterize
import Definitions.hex_23.hex_ec.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_HeightOnePrimePrincipalLocal
import Definitions.hex_ab.hex_81.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_CodimOnePointMinimalPrime
import Definitions.hex_ca.hex_f2.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_OrderAtCodimOneEqOne
import Definitions.hex_ac.hex_08.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_OrderOffCodimOneEqZero
import Definitions.hex_74.hex_66.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_ExistsPrimeCartierDivisor
import Theorems.hex_0e.hex_8a.Thm_GlobalTheory_DetIdeal_exists_local_generator
import Theorems.hex_25.hex_3d.Thm_GlobalTheory_Frames_exists_local_generator
import Theorems.hex_4a.hex_ab.Thm_GlobalTheory_IdealIdele_exists_local_generator
import Theorems.hex_52.hex_d9.Thm_GlobalTheory_LocalNorm_exists_local_generator
import Theorems.hex_51.hex_2c.Thm_GlobalTheory_PicAffineSpace_exists_local_generator

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.CechPic GlobalTheory.QCoh GlobalTheory.Discrepancy GlobalTheory.LogPair
open GlobalTheory GlobalTheory.PrimeDivCartier

theorem GlobalTheory.PrimeDivCartier.exists_local_generator (R S : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CommRing S] [IsDomain S] [Algebra R S] (p P : Ideal R) [p.IsPrime]
    [IsLocalization.AtPrime S p] [UniqueFactorizationMonoid S] (hP : P.IsPrime) (hPp : P ≤ p)
    (hP0 : P ≠ ⊥) (hmin : ∀ Q : Ideal R, Q.IsPrime → Q ≠ ⊥ → Q ≤ P → Q = P) :
    ∃ a ∈ P, a ≠ 0 ∧ ∃ t ∉ p, ∀ g ∈ P, ∃ r, t * g = a * r := by sorry
