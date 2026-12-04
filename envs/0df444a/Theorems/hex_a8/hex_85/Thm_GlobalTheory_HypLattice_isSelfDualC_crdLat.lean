-- Prove2me | Theorems.hex_a8.hex_85.Thm_GlobalTheory_HypLattice_isSelfDualC_crdLat
-- name    : GlobalTheory.HypLattice.isSelfDualC_crdLat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:55:33.470162+00:00
-- url     : https://prove2.me/theorems/a885fa60-6760-518c-918f-18f0d29230c7
-- title:
--   Hyp Lattice: is Self Dual C crd Lat
-- statement:
--   The Hyp Lattice construction uses the is Self Dual C crd Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsSelfDualCHyperbolicExtensionLatticeConjStable.lean#L219-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsSelfDualCHyperbolicExtensionLatticeConjStable.lean#L219-L235

import Mathlib
import Definitions.hex_a2.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_FlatSpaceComponents
import Definitions.hex_1d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCHyperbolicExtensionLatticeConjStable
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain
open scoped nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HypLattice
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents Formalism.L2.Herm
variable {D : D7}

theorem GlobalTheory.HypLattice.isSelfDualC_crdLat (Y : HSp D) {Λ : Submodule (𝓞 D.host.E) Y.V} (h : Submodule.IsLattice D.host.E Λ)
    (hd : ∀ y, y ∈ Λ ↔ ∀ x ∈ Λ, Y.hT x y ∈ (algebraMap (𝓞 D.host.E) D.host.E).range) :
    Formalism.IndefR.Datum.IsSelfDualC Y (crdLat Y Λ) := by sorry
