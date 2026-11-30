-- Prove2me | Theorems.hex_63.hex_9c.Thm_GlobalTheory_HodgeCoh_omegaPull_toOmega
-- name    : GlobalTheory.HodgeCoh.omegaPull_toOmega
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:06:08.117323+00:00
-- url     : https://prove2.me/theorems/639c9777-6599-5625-8a0f-d16f579fe8c7
-- title:
--   Hodge Coh: omega Pull to Omega
-- statement:
--   The Hodge Coh construction uses the omega Pull to Omega property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/CoeEqAlgebraMapZeroEquiv.lean#L171-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/CoeEqAlgebraMapZeroEquiv.lean#L171-L178

import Mathlib
import Definitions.hex_66.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_HdimEqZeroOfSubsingleton
import Definitions.hex_fc.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ComparisonMemCechHodgeFiltration
import Definitions.hex_37.hex_28.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_HigherDirectImagesVanishOfIsAffineHom
import Definitions.hex_68.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_CoeEqAlgebraMapZeroEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Opposite ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.HodgeCoh
open GlobalTheory.CechDR
variable {k : Type} [CommRing k] {X : Scheme.{0}}
variable {X' : Scheme.{0}} {s : X ⟶ Sp k} {s' : X' ⟶ Sp k} {f : X' ⟶ X}

theorem GlobalTheory.HodgeCoh.omegaPull_toOmega (hf : f ≫ s = s') (j : ℕ) (U : X.Opens) (x : OmU s U j) :
    (omegaPull hf j).val.app (op U) ((toOmega s j).app (op U) x) =
      (toOmega s' j).app (op (f ⁻¹ᵁ U)) (formPull hf U j x) := by sorry
