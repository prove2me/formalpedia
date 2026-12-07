-- Prove2me | Theorems.hex_91.hex_21.Thm_UpperTheory_Gal_TP_Sub_denseId_holds
-- name    : UpperTheory.Gal.TP.Sub.denseId_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:39:29.646697+00:00
-- url     : https://prove2.me/theorems/91217c41-07cf-5409-addb-4bc258d998c0
-- title:
--   Sub: dense Id holds
-- statement:
--   The Sub construction uses the dense Id holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/SplitLineSubtraction/PDenseId.lean#L12-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/SplitLineSubtraction/PDenseId.lean#L12-L35

import Mathlib
import Definitions.hex_6d.hex_16.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_SplitLineSubtraction_SubtractOf
import Definitions.hex_83.hex_35.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DeRhamWeightDirectSum
import Definitions.hex_e0.hex_0f.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_SplitLineSubtraction_PDenseId
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open Formalism.MainNotions.SumRepresentations.At (sumRep)
open UpperTheory UpperTheory.Gal UpperTheory.Gal.TP UpperTheory.Gal.TP.Sub

theorem UpperTheory.Gal.TP.Sub.denseId_holds : CpFacts → DgFacts → DenseId := by sorry
