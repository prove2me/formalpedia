-- Prove2me | Theorems.hex_da.hex_13.Thm_UpperTheory_Gal_TP_Sub_pstOfDR_holds
-- name    : UpperTheory.Gal.TP.Sub.pstOfDR_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:34:42.568584+00:00
-- url     : https://prove2.me/theorems/da13e731-4cc3-5cd2-b968-deaddbfc027c
-- title:
--   Sub: pst Of DR holds
-- statement:
--   The Sub construction uses the pst Of DR holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/SplitLineSubtraction/PPstOfDR.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/SplitLineSubtraction/PPstOfDR.lean#L11-L15

import Mathlib
import Definitions.hex_6d.hex_16.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_SplitLineSubtraction_SubtractOf
import Definitions.hex_0f.hex_76.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_SplitLineSubtraction_PPstOfDR
import Theorems.hex_e2.hex_0e.Thm_GlobalTheory_LocGL_IsSpeh_tw
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.HeckeGal GlobalTheory.UnitaryBC
open Formalism.MainNotions.SumRepresentations.At (sumRep)
open GlobalTheory.TripleGal (rk1)
open UpperTheory.V.Af (FrobEig algSat RepIso tw)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory.Gal.TP.Sub

theorem UpperTheory.Gal.TP.Sub.pstOfDR_holds :
    GlobalTheory.Published.DeRhamPotSemistable → PstOfDR := by sorry
