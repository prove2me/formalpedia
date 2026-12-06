-- Prove2me | Theorems.hex_c0.hex_11.Thm_UpperTheory_Gal_TP_Skew_spacesEx_of
-- name    : UpperTheory.Gal.TP.Skew.spacesEx_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:19:35.894015+00:00
-- url     : https://prove2.me/theorems/c0110f87-1390-5001-9f19-ce38abecfe92
-- title:
--   Skew: spaces Ex of
-- statement:
--   The Skew construction uses the spaces Ex of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/CartanIdeles/SpacesExOf.lean#L121-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/CartanIdeles/SpacesExOf.lean#L121-L125

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_f2.hex_11.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Galois
import Definitions.hex_5d.hex_d6.Def_GroundTheory_GlobalFields_GlobalReciprocity_General
import Definitions.hex_a3.hex_e1.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_CartanIdeles_SpacesExOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped nonZeroDivisors Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open UpperTheory UpperTheory.Gal UpperTheory.Gal.TP UpperTheory.Gal.TP.Skew
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open GroundTheory.Global GroundTheory.Global.IdeleGroup

theorem UpperTheory.Gal.TP.Skew.spacesEx_of (h₁ : LineEx) (h₂ : PosEx) (h₃ : StdHerm) (h₄ : LineSkew) : SpacesEx := by sorry
