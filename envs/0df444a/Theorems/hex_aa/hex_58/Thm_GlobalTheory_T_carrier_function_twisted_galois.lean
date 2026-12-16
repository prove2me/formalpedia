-- Prove2me | Theorems.hex_aa.hex_58.Thm_GlobalTheory_T_carrier_function_twisted_galois
-- name    : GlobalTheory.T.carrier_function_twisted_galois
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:28:15.855728+00:00
-- url     : https://prove2.me/theorems/aa586a98-af73-5ded-a534-fbe376023ed1
-- title:
--   T: carrier function twisted galois
-- statement:
--   The T construction uses the carrier function twisted galois property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/CarrierFunctionTwistedGaloisStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/CarrierFunctionTwistedGaloisStatement.lean#L9-L10

import Mathlib
import Definitions.hex_7b.hex_82.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_CarrierFunctionTwistedGalois
import Definitions.hex_16.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CarrierDimInvFunHostFixingAutInvariant
import Definitions.hex_d2.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullLinInjective
import Definitions.hex_e4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdCone
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_bd.hex_b2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_CarrierFunctionTwistedGaloisStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolFan.CarDim GlobalTheory.CompanionTheory.Ar.Fan
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.carrier_function_twisted_galois : ∀ (O : Type) [CommRing O] [IsDedekindDomain O] [CharZero O] [Module.Finite ℤ O] (bar : O → O) (w0 : O), CMOrd O bar → ∀ (ψ : InvFun O), IsTwG w0 ψ → IsTwG w0 (carFun bar ψ) := by sorry
