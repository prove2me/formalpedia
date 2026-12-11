-- Prove2me | Theorems.hex_bc.hex_8f.Thm_GlobalTheory_JacobianDerivation_isRegularLocalRing_quotient
-- name    : GlobalTheory.JacobianDerivation.isRegularLocalRing_quotient
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T22:49:09.301677+00:00
-- url     : https://prove2.me/theorems/bc8f869d-c4d9-59a5-9665-1eba74e622c0
-- title:
--   Jacobian Derivation: is Regular Local Ring quotient
-- statement:
--   The Jacobian Derivation construction uses the is Regular Local Ring quotient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsRegularLocalRingQuotientOfDetDerivationUnit.lean#L9-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsRegularLocalRingQuotientOfDetDerivationUnit.lean#L9-L99

import Mathlib
import Definitions.hex_fc.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuotientSpanRange
import Definitions.hex_fc.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationExtendLocalizationAtPrime
import Definitions.hex_c5.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegularLocalRingQuotientOfDetDerivationUnit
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
open GlobalTheory GlobalTheory.JacobianDerivation

theorem GlobalTheory.JacobianDerivation.isRegularLocalRing_quotient : ∀ (T : Type) [CommRing T] [IsRegularRing T] (h : ℕ) (f : Fin h → T)
    (D : Fin h → Derivation ℤ T T) (n : Ideal T) [n.IsPrime], (∀ j, f j ∈ n) →
    (Matrix.of fun i j => D i (f j)).det ∉ n →
    IsRegularLocalRing (Localization.AtPrime n ⧸
      (Ideal.span (Set.range f)).map (algebraMap T (Localization.AtPrime n))) := by sorry
