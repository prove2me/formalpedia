-- Prove2me | Theorems.hex_d2.hex_09.Thm_GlobalTheory_SHColim_isStalk_O
-- name    : GlobalTheory.SHColim.isStalk_O
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T02:26:25.304457+00:00
-- url     : https://prove2.me/theorems/d2093afa-9f23-5df7-9069-fc10cafa126e
-- title:
--   SHColim: is Stalk O
-- statement:
--   The SHColim construction uses the is Stalk O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/StrictlyHenselianIsColimit.lean#L355-L359
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/StrictlyHenselianIsColimit.lean#L355-L359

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

theorem GlobalTheory.SHColim.isStalk_O (B : Subalgebra ℤ A) :
    IsStalk (O A B) (Spec.map (CommRingCat.ofHom (fromB B))) := by sorry
