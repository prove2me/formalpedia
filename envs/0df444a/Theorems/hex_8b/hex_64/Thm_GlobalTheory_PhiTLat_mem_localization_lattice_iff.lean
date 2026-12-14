-- Prove2me | Theorems.hex_8b.hex_64.Thm_GlobalTheory_PhiTLat_mem_localization_lattice_iff
-- name    : GlobalTheory.PhiTLat.mem_localization_lattice_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T16:28:12.313577+00:00
-- url     : https://prove2.me/theorems/8b64c885-bfee-5223-b831-27f63980ac37
-- title:
--   Phi TLat: mem localization lattice iff
-- statement:
--   The Phi TLat construction uses the mem localization lattice iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AdelicPointsSameBadComponentsSameLocalization.lean#L90-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AdelicPointsSameBadComponentsSameLocalization.lean#L90-L103

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_1e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FirstCoupledKernelEquivariantCosets
import Definitions.hex_da.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalizationUnimodularCompanionEqStatement
import Definitions.hex_25.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HermitianLocalisationAdelicPointLatticeEqStatement
import Definitions.hex_90.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicPointLatticeFgOfFullStatement
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicPointsSameBadComponentsSameLocalization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV Formalism.UG
open Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat
open scoped TensorProduct
open GlobalTheory GlobalTheory.PhiTLat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : Fields} (s : Seam D X) {n : ℕ}

theorem GlobalTheory.PhiTLat.mem_localization_lattice_iff (P : HeightOneSpectrum (𝓞 X.E)) (N : Submodule (𝓞 X.E) (Sp X.E n)) (x : Sp X.E n) :
    x ∈ Formalism.HermitianLatticesTheory.localization₂ P.asIdeal N ↔ (fun i => s.iE (x i)) ∈ Formalism.HermitianLatticesTheory.localization₂ (seamP s P).asIdeal (s.lat N) := by sorry
