-- Prove2me | Theorems.hex_95.hex_6e.Thm_P2M_UpperTheory_GalS_g3__f0f740e0bbf2
-- name    : P2M_UpperTheory_GalS_g3__f0f740e0bbf2
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T22:45:45.723704+00:00
-- url     : https://prove2.me/theorems/956e260a-dc55-520d-8b67-30aecaefa87e
-- title:
--   P2 M Upper Theory Gal S g3  f0f740e0bbf2: P2 M Upper Theory Gal S g3  f0f740e0bbf2
-- statement:
--   The P2 M Upper Theory Gal S g3  f0f740e0bbf2 construction uses the P2 M Upper Theory Gal S g3  f0f740e0bbf2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/DistinctAbsIrredConstituents.lean#L36-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/DistinctAbsIrredConstituents.lean#L36-L36

import Definitions.hex_ca.hex_ed.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_TrivialLocalCondition
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_bb.hex_73.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_DistinctAbsIrredConstituents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalS
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain Formalism.MainNotions.SumRepresentations Formalism.MainNotions.SumRepresentations.At
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂)
variable {N}

theorem P2M_UpperTheory_GalS_g3__f0f740e0bbf2 {i : N.Loc} {r : N.X i → (G H.E N.Om →* GL (Fin R.nV) (N.O i))} (h : _root_.UpperTheory.GalS.G3 N i r) : _root_.UpperTheory.GalS.G3 N i r := by sorry

alias «UpperTheory».«GalS».«g3'» := P2M_UpperTheory_GalS_g3__f0f740e0bbf2
