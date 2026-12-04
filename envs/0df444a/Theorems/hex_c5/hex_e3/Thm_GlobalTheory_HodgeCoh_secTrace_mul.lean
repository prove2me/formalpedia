-- Prove2me | Theorems.hex_c5.hex_e3.Thm_GlobalTheory_HodgeCoh_secTrace_mul
-- name    : GlobalTheory.HodgeCoh.secTrace_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T14:06:53.958847+00:00
-- url     : https://prove2.me/theorems/c5e3e10d-bd37-54e0-9ffc-8dad4e815214
-- title:
--   Hodge Coh: sec Trace mul
-- statement:
--   The Hodge Coh construction uses the sec Trace mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/OmegaPullOmegaTraceOfSecTraceOne.lean#L50-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/OmegaPullOmegaTraceOfSecTraceOne.lean#L50-L56

import Mathlib
import Definitions.hex_7d.hex_93.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SurjectiveOfLocallySurjective
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecImageNonzeroLocus
import Definitions.hex_72.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OmegaPullId
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OmegaPullOmegaTraceOfSecTraceOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.HodgeCoh
open GlobalTheory.CechDR
variable {k : Type} [CommRing k] {X X' : Scheme.{0}} (s : X ⟶ Sp k) (s' : X' ⟶ Sp k) (f : X' ⟶ X)
variable {s s' f}
variable [IsFinite f] [Etale f]

theorem GlobalTheory.HodgeCoh.secTrace_mul {U : X.Opens} (hU : IsAffineOpen U) (b : Sec s U) (b' : Sec s' (f ⁻¹ᵁ U)) :
    secTrace s s' hU (appSec s s' f U b * b') = b * secTrace s s' hU b' := by sorry
