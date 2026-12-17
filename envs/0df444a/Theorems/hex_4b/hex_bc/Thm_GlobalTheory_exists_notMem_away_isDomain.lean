-- Prove2me | Theorems.hex_4b.hex_bc.Thm_GlobalTheory_exists_notMem_away_isDomain
-- name    : GlobalTheory.exists_notMem_away_isDomain
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:42:44.59099+00:00
-- url     : https://prove2.me/theorems/4bbcf80f-2717-500a-bdf6-3d19da338674
-- title:
--   Global Theory: exists not Mem away is Domain
-- statement:
--   The Global Theory construction uses the exists not Mem away is Domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsAffineDomainNbhdNormal.lean#L10-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsAffineDomainNbhdNormal.lean#L10-L52

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_13.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationBaseChangeModels
import Definitions.hex_77.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineDomainNbhdNormal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
open GlobalTheory

theorem GlobalTheory.exists_notMem_away_isDomain {A L : Type} [CommRing A] [IsNoetherianRing A] [CommRing L]
    [IsDomain L] [Algebra A L] (p : Ideal A) [p.IsPrime] [IsLocalization.AtPrime L p] :
    ∃ f : A, f ∉ p ∧ ∀ (B : Type) [CommRing B] [Algebra A B] [IsLocalization.Away f B],
      IsDomain B := by sorry
