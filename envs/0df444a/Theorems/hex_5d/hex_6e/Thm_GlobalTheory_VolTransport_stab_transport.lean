-- Prove2me | Theorems.hex_5d.hex_6e.Thm_GlobalTheory_VolTransport_stab_transport
-- name    : GlobalTheory.VolTransport.stab_transport
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:49:09.873858+00:00
-- url     : https://prove2.me/theorems/5d6e3901-8682-54e4-a67b-38284ce788f9
-- title:
--   Vol Transport: stab transport
-- statement:
--   The Vol Transport construction uses the stab transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsVolumeTransportOfLatticeIsometry.lean#L206-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsVolumeTransportOfLatticeIsometry.lean#L206-L231

import Mathlib
import Definitions.hex_66.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ReLatSelf
import Definitions.hex_65.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_AdelicUnitaryGroups
import Definitions.hex_6e.hex_d9.Def_Formalism_LocalToGlobal_BesselHermitianTheta_IsAutFunDef
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_a7.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsVolumeTransportOfLatticeIsometry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.VolTransport
open Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
  {σ : E →ₐ[F] E} {M N : ℕ} {J : Matrix (Fin M) (Fin M) E} {J' : Matrix (Fin N) (Fin N) E}
  {T : Matrix (Fin N) (Fin M) E} {T' : Matrix (Fin M) (Fin N) E}

theorem GlobalTheory.VolTransport.stab_transport (h : IsoPair (σ : E →+* E) J J' T T') {L : Set (Fin M → E)}
    {L' : Set (Fin N → E)} (hL : ∀ x ∈ L, T *ᵥ x ∈ L') (hL' : ∀ x ∈ L', T' *ᵥ x ∈ L)
    (g : HA (AF F) σ J) :
    (∀ y, y ∈ latHat F E L' ↔ finMat σ J' (conjA h g) *ᵥ y ∈ latHat F E L') ↔
      ∀ y, y ∈ latHat F E L ↔ finMat σ J g *ᵥ y ∈ latHat F E L := by sorry
