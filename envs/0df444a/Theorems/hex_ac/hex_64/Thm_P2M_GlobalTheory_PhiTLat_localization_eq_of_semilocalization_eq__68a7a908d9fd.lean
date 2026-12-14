-- Prove2me | Theorems.hex_ac.hex_64.Thm_P2M_GlobalTheory_PhiTLat_localization_eq_of_semilocalization_eq__68a7a908d9fd
-- name    : P2M_GlobalTheory_PhiTLat_localization_eq_of_semilocalization_eq__68a7a908d9fd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T16:28:34.341944+00:00
-- url     : https://prove2.me/theorems/ac64dfa4-b669-54ba-ae81-284a754c901c
-- title:
--   P2 M Global Theory Phi TLat localization eq of semilocalization eq  68a7a908d9fd: P2 M Global Theory Phi TLat localization eq of semilocalization eq  68a7a908d9fd
-- statement:
--   The P2 M Global Theory Phi TLat localization eq of semilocalization eq  68a7a908d9fd construction uses the P2 M Global Theory Phi TLat localization eq of semilocalization eq  68a7a908d9fd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AdelicPointsSameBadComponentsSameLocalization.lean#L24-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AdelicPointsSameBadComponentsSameLocalization.lean#L24-L38

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_1e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FirstCoupledKernelEquivariantCosets
import Definitions.hex_da.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalizationUnimodularCompanionEqStatement
import Definitions.hex_25.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HermitianLocalisationAdelicPointLatticeEqStatement
import Definitions.hex_90.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicPointLatticeFgOfFullStatement
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicPointsSameBadComponentsSameLocalization
import Theorems.hex_be.hex_76.Thm_Formalism_MainNotions_OrbitPlaces_KG_loc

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

theorem P2M_GlobalTheory_PhiTLat_localization_eq_of_semilocalization_eq__68a7a908d9fd {E : Type} [Field E] [NumberField E] [StarRing E] (Q : HeightOneSpectrum (𝓞 E)) {n : ℕ}
    {Λ Λ₁ : Submodule (𝓞 E) (Fin n → E)} (h : Formalism.HermitianLatticesTheory.loc (K := E) Q.asIdeal Λ = Formalism.HermitianLatticesTheory.loc (K := E) Q.asIdeal Λ₁) :
    Formalism.HermitianLatticesTheory.localization₂ Q.asIdeal Λ = Formalism.HermitianLatticesTheory.localization₂ Q.asIdeal Λ₁ := by sorry

alias «GlobalTheory».«PhiTLat».«localization_eq_of_semilocalization_eq'» := P2M_GlobalTheory_PhiTLat_localization_eq_of_semilocalization_eq__68a7a908d9fd
