-- Prove2me | Theorems.hex_c4.hex_23.Thm_GlobalTheory_AdIsom_SelfDualGlue_vA_flat
-- name    : GlobalTheory.AdIsom.SelfDualGlue.vA_flat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T22:51:45.319204+00:00
-- url     : https://prove2.me/theorems/c4232522-fade-5c82-95f3-06a1332aa786
-- title:
--   Self Dual Glue: v A flat
-- statement:
--   The Self Dual Glue construction uses the v A flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsAdelicGlueVectorOfSelfDualPrimitive.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsAdelicGlueVectorOfSelfDualPrimitive.lean#L15-L16

import Mathlib
import Definitions.hex_e8.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatGlueLatIffDual
import Definitions.hex_17.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsAdelicGlueVectorOfSelfDualPrimitive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Matrix
open Formalism.L2.DIV (Pl)
open Formalism.IndefR.Lev (EAf)
open Formalism.IndefR.Datum (IsSelfDualC)
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents GlobalTheory.AdIsom
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AdIsom GlobalTheory.AdIsom.SelfDualGlue
variable {D : D7} {u : D.what₂.Word} {Y X : HSp D} {ι : X.V →ₗ[D.host.E] Y.V} {z : Y.V}

theorem GlobalTheory.AdIsom.SelfDualGlue.vA_flat (x : X.V) (a : D.host.E) : vA Y (ι x + a • z) = mA Y X ι *ᵥ vA X x + inc D a • vA Y z := by sorry
