-- Prove2me | Theorems.hex_b7.hex_22.Thm_GlobalTheory_VolTransport_frame_iff
-- name    : GlobalTheory.VolTransport.frame_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:03:01.441068+00:00
-- url     : https://prove2.me/theorems/b722beb0-881d-5705-ada2-a26566739355
-- title:
--   Vol Transport: frame iff
-- statement:
--   The Vol Transport construction uses the frame iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsVolumeTransportOfLatticeIsometry.lean#L183-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsVolumeTransportOfLatticeIsometry.lean#L183-L196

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
variable {E : Type} [Field E] {σ : E →+* E} {M N : ℕ} {J : Matrix (Fin M) (Fin M) E}
  {J' : Matrix (Fin N) (Fin N) E} {T : Matrix (Fin N) (Fin M) E} {T' : Matrix (Fin M) (Fin N) E}

theorem GlobalTheory.VolTransport.frame_iff (h : IsoPair σ J J' T T') (τ : E →+* ℂ) {ι : Type} [Fintype ι] (b : Matrix ι ι ℂ)
    (A : Matrix ι (Fin N) ℂ) (x : Matrix (Fin M) (Fin M) ℂ) :
    b * A = A * (T.map τ * x * T'.map τ) ↔ b * (A * T.map τ) = A * T.map τ * x := by sorry
