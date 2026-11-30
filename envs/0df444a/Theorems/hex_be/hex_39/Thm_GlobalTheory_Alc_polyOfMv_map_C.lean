-- Prove2me | Theorems.hex_be.hex_39.Thm_GlobalTheory_Alc_polyOfMv_map_C
-- name    : GlobalTheory.Alc.polyOfMv_map_C
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:10:59.377481+00:00
-- url     : https://prove2.me/theorems/be3943f7-2bf5-54f0-90d8-eaf7241d3fe3
-- title:
--   Alc: poly Of Mv map C
-- statement:
--   The Alc construction uses the poly Of Mv map C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RowPolarizationMemOfIsGLSchemeSubmodule.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RowPolarizationMemOfIsGLSchemeSubmodule.lean#L15-L20

import Mathlib
import Definitions.hex_88.hex_09.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodTopBot
import Definitions.hex_0e.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
import Definitions.hex_d1.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RowPolarizationOperatorsRelationsDivPowBaseChangStatement
import Definitions.hex_83.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RowPolarizationMemOfIsGLSchemeSubmodule
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BasicNotions GlobalTheory.Alc
noncomputable section
open GlobalTheory GlobalTheory.Alc

theorem GlobalTheory.Alc.polyOfMv_map_C (k : Type) [CommRing k] (σ : Type) (f : MvPolynomial σ k) :
    polyOfMv k σ (map (algebraMap k (Polynomial k)) f) = Polynomial.C f := by sorry
