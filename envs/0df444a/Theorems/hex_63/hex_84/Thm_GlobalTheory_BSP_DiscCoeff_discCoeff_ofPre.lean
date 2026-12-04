-- Prove2me | Theorems.hex_63.hex_84.Thm_GlobalTheory_BSP_DiscCoeff_discCoeff_ofPre
-- name    : GlobalTheory.BSP.DiscCoeff.discCoeff_ofPre
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T07:02:05.184833+00:00
-- url     : https://prove2.me/theorems/63844b9e-328e-5651-b26a-86574b73e5ac
-- title:
--   Disc Coeff: disc Coeff of Pre
-- statement:
--   The Disc Coeff construction uses the disc Coeff of Pre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTopologicalBasisCoeffDiscExtension.lean#L116-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTopologicalBasisCoeffDiscExtension.lean#L116-L118

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_28.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTopologicalBasisCoeffDiscExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.DiscCoeff
variable {l : ℕ}
variable (l) {A S : Type} [CommRing A] [CommRing S] (s : S →+* A) (u : S) (ρ : ℝ≥0) (c : A →+ S)
variable {l s u ρ c}
variable (hc : ∀ a x, c (s a * x) = a * c x)
include hc
variable (l s u ρ c)
variable {l s u ρ c}

theorem GlobalTheory.BSP.DiscCoeff.discCoeff_ofPre (y : PreDisc l (s u) ρ) :
    discCoeff l s u ρ c hc (ofPre l (s u) ρ y) = ofPre l u ρ (preCoeff l s u ρ c y) := by sorry
