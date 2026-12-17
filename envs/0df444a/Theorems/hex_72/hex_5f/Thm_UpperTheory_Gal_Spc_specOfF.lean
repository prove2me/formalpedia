-- Prove2me | Theorems.hex_72.hex_5f.Thm_UpperTheory_Gal_Spc_specOfF
-- name    : UpperTheory.Gal.Spc.specOfF
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:21:18.744812+00:00
-- url     : https://prove2.me/theorems/725f5b93-ad4a-5e05-8d9b-64f7b643e48e
-- title:
--   Spc: spec Of F
-- statement:
--   The Spc construction uses the spec Of F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ScalarCommutation/SpecOfF.lean#L179-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ScalarCommutation/SpecOfF.lean#L179-L227

import Mathlib
import Definitions.hex_9a.hex_11.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_TypeSlice
import Definitions.hex_85.hex_bc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_VanForms
import Definitions.hex_e0.hex_1d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_VanPairs
import Definitions.hex_e8.hex_8c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_CuspIdeal
import Definitions.hex_09.hex_e0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_PolySupp
import Definitions.hex_a4.hex_79.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_ClsMove
import Definitions.hex_e6.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDoubleCosetDefiniteHermitianFormLevelStatement
import Definitions.hex_71.hex_97.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_CommOfOpen
import Definitions.hex_c5.hex_53.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_SpecAlg
import Definitions.hex_1c.hex_5d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_SpecOfF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix NumberField Polynomial GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCx GlobalTheory.LKDef GlobalTheory.RootSumWeights GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen
open UpperTheory.Gal.CertificateRingHomMap (wop wmul)
open UpperTheory.Gal.LocalSmoothExtension
open Formalism.UG (Hecke)
open scoped TensorProduct Classical

theorem UpperTheory.Gal.Spc.specOfF :
    UpperTheory.Gal.Spc.SpecOfF := by sorry
