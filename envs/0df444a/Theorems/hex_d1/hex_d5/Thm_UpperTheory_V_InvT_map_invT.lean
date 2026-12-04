-- Prove2me | Theorems.hex_d1.hex_d5.Thm_UpperTheory_V_InvT_map_invT
-- name    : UpperTheory.V.InvT.map_invT
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:48:32.357866+00:00
-- url     : https://prove2.me/theorems/d1d52b85-93ef-5f15-b9f5-0694e760b669
-- title:
--   Inv T: map inv T
-- statement:
--   The Inv T construction uses the map inv T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/RInv2.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/RInv2.lean#L21-L22

import Mathlib
import Definitions.hex_99.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_BlochKatoSelmerVanishes
import Definitions.hex_48.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOfBasis
import Definitions.hex_4e.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RInv2
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix MeasureTheory GlobalTheory.CuspRep
open UpperTheory UpperTheory.V UpperTheory.V.InvT
variable {R S : Type} [CommRing R] [CommRing S] {a : ℕ}

theorem UpperTheory.V.InvT.map_invT (f : R →+* S) (g : GL (Fin a) R) :
    GeneralLinearGroup.map f (invT a R g) = invT a S (GeneralLinearGroup.map f g) := by sorry
