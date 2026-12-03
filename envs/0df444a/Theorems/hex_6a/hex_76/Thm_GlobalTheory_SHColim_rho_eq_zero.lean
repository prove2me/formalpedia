-- Prove2me | Theorems.hex_6a.hex_76.Thm_GlobalTheory_SHColim_rho_eq_zero
-- name    : GlobalTheory.SHColim.rho_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T02:26:25.740912+00:00
-- url     : https://prove2.me/theorems/6a76f607-f8b1-5e16-bc71-e922166ba0c7
-- title:
--   SHColim: rho eq zero
-- statement:
--   The SHColim construction uses the rho eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/StrictlyHenselianIsColimit.lean#L326-L327
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/StrictlyHenselianIsColimit.lean#L326-L327

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_1f.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStrictHenselisation
import Definitions.hex_95.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgHomExtLocalization
import Definitions.hex_e7.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndEtaleLocalizedPiecesTrans
import Definitions.hex_a1.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStrictHenselisationOfDirectedUnion
import Definitions.hex_ff.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsRingHomOfIsStrictHenselisation
import Definitions.hex_d0.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StrictlyHenselianIsColimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
noncomputable section
open IsLocalRing
open GlobalTheory GlobalTheory.SHColim
attribute [instance] SHD.ring SHD.alg SHD.hens SHD.loc
variable {A : Type} [CommRing A] [HenselianLocalRing A] [IsSepClosed (ResidueField A)]

theorem GlobalTheory.SHColim.rho_eq_zero {B : Subalgebra ℤ A} (x : O A B) (hx : x ∈ maximalIdeal (O A B)) : ρ A B x = 0 := by sorry
