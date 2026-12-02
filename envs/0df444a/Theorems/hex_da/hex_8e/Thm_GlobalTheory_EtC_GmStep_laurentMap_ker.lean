-- Prove2me | Theorems.hex_da.hex_8e.Thm_GlobalTheory_EtC_GmStep_laurentMap_ker
-- name    : GlobalTheory.EtC.GmStep.laurentMap_ker
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T10:54:20.322303+00:00
-- url     : https://prove2.me/theorems/da8eea61-4761-53ee-b1c2-eb08bd2d1e28
-- title:
--   Gm Step: laurent Map ker
-- statement:
--   The Gm Step construction uses the laurent Map ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LaurentMapIsIntegral.lean#L132-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LaurentMapIsIntegral.lean#L132-L146

import Mathlib
import Definitions.hex_39.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentVarUnit
import Definitions.hex_a1.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentMapIsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite Simplicial
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.GmStep
variable (R : Type) [CommRing R]
variable {R}
open CategoryTheory Limits AlgebraicGeometry Opposite Simplicial
variable (R : Type) [CommRing R]
variable {R}

theorem GlobalTheory.EtC.GmStep.laurentMap_ker {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (hk : RingHom.ker f ≤ nilradical A) :
    RingHom.ker (_root_.GlobalTheory.EtC.GmStep.laurentMap f) ≤ nilradical (LaurentPolynomial A) := by sorry
