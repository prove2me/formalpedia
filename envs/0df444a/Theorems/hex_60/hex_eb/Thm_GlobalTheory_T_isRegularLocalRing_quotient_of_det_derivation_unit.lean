-- Prove2me | Theorems.hex_60.hex_eb.Thm_GlobalTheory_T_isRegularLocalRing_quotient_of_det_derivation_unit
-- name    : GlobalTheory.T.isRegularLocalRing_quotient_of_det_derivation_unit
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-11T05:37:55.137669+00:00
-- url     : https://prove2.me/theorems/60eb3c23-2e7f-50c9-af2d-146ceb68f3ba
-- title:
--   T: is Regular Local Ring quotient of det derivation unit
-- statement:
--   The T construction uses the is Regular Local Ring quotient of det derivation unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsRegularLocalRingQuotientOfDetDerivationUnitStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsRegularLocalRingQuotientOfDetDerivationUnitStatement.lean#L6-L7

import Mathlib
import Definitions.hex_c5.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegularLocalRingQuotientOfDetDerivationUnit
import Mathlib
import Definitions.hex_7f.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegularLocalRingQuotientOfDetDerivationUnitStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isRegularLocalRing_quotient_of_det_derivation_unit : ∀ (T : Type) [CommRing T] [IsRegularRing T] (h : ℕ) (f : Fin h → T) (D : Fin h → Derivation ℤ T T) (n : Ideal T) [n.IsPrime], (∀ j, f j ∈ n) → (Matrix.of fun i j => D i (f j)).det ∉ n → IsRegularLocalRing (Localization.AtPrime n ⧸ (Ideal.span (Set.range f)).map (algebraMap T (Localization.AtPrime n))) := by sorry
