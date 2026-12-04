-- Prove2me | Theorems.hex_5d.hex_d3.Thm_GlobalTheory_LatAdFG_latAd_eq_globLat
-- name    : GlobalTheory.LatAdFG.latAd_eq_globLat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:56:37.70565+00:00
-- url     : https://prove2.me/theorems/5dd3ed8c-bff6-5c2c-98de-f0bad3746d66
-- title:
--   Lat Ad FG: lat Ad eq glob Lat
-- statement:
--   The Lat Ad FG construction uses the lat Ad eq glob Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AdelicPointLatticeFgOfFull.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AdelicPointLatticeFgOfFull.lean#L10-L14

import Mathlib
import Definitions.hex_64.hex_58.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_IsOrthCo
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_0a.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicPointLatticeFgOfFull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.PairingIndexBounds.F
open scoped TensorProduct
open GlobalTheory GlobalTheory.LatAdFG

theorem GlobalTheory.LatAdFG.latAd_eq_globLat {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {N : ℕ}
    (x : GL (Fin N) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) (Lb : Submodule (𝓞 E) (Fin N → E)) :
    latAd x Lb = Formalism.UG.CS.globLat x Lb := by sorry
