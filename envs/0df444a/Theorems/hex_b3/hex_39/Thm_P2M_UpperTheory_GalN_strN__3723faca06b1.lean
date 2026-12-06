-- Prove2me | Theorems.hex_b3.hex_39.Thm_P2M_UpperTheory_GalN_strN__3723faca06b1
-- name    : P2M_UpperTheory_GalN_strN__3723faca06b1
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T19:58:54.415503+00:00
-- url     : https://prove2.me/theorems/b3397bd6-ae33-5173-b47b-7754fd9bcee1
-- title:
--   P2 M Upper Theory Gal N str N  3723faca06b1: P2 M Upper Theory Gal N str N  3723faca06b1
-- statement:
--   The P2 M Upper Theory Gal N str N  3723faca06b1 construction uses the P2 M Upper Theory Gal N str N  3723faca06b1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/StringRepresentations/HeckeCharacterEqualityOfRealisation.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/StringRepresentations/HeckeCharacterEqualityOfRealisation.lean#L24-L25

import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_48.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SixthDecomposition
import Definitions.hex_8d.hex_b0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_RowRepAtGN
import Definitions.hex_4b.hex_d0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_HeckeCharacterEqualityOfRealisation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalN
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain

theorem P2M_UpperTheory_GalN_strN__3723faca06b1 {D : D7} {i : D.nd.Loc} {p : Part D.naut.CG} {R : G D.host.E D.nd.Om →* GL (Fin p.a) (Qbar (D.nd.l i))}
    (h : IsStringRepN D i p R) : IsStringRepN D i p R := by sorry

alias «UpperTheory».«GalN».«strN'» := P2M_UpperTheory_GalN_strN__3723faca06b1
