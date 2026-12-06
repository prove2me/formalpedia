-- Prove2me | Theorems.hex_c0.hex_a7.Thm_GlobalTheory_GenFiniteFibre_eq_genericPoint_of_isField
-- name    : GlobalTheory.GenFiniteFibre.eq_genericPoint_of_isField
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T18:54:42.043479+00:00
-- url     : https://prove2.me/theorems/c0a70e26-b145-5659-823d-724242b143bf
-- title:
--   Gen Finite Fibre: eq generic Point of is Field
-- statement:
--   The Gen Finite Fibre construction uses the eq generic Point of is Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericPointPreimageGeneric.lean#L21-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericPointPreimageGeneric.lean#L21-L31

import Mathlib
import Definitions.hex_e2.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericFiniteMaps
import Definitions.hex_34.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenFiniteCompDegreeMul
import Definitions.hex_8e.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericPointPreimageGeneric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GenFiniteFibre

theorem GlobalTheory.GenFiniteFibre.eq_genericPoint_of_isField {X : Scheme.{0}} [IsIntegral X] (x : X)
    (h : IsField (X.presheaf.stalk x)) : x = genericPoint X := by sorry
