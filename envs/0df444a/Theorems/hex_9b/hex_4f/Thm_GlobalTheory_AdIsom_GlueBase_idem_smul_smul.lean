-- Prove2me | Theorems.hex_9b.hex_4f.Thm_GlobalTheory_AdIsom_GlueBase_idem_smul_smul
-- name    : GlobalTheory.AdIsom.GlueBase.idem_smul_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:57:57.596863+00:00
-- url     : https://prove2.me/theorems/9b4f159c-fab8-54ba-a30d-cd29018897a6
-- title:
--   Glue Base: idem smul smul
-- statement:
--   The Glue Base construction uses the idem smul smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsGlueBaseDataOfIsAdelicGlueVector.lean#L32-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsGlueBaseDataOfIsAdelicGlueVector.lean#L32-L33

import Mathlib
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_a5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsGlueBaseDataOfIsAdelicGlueVector
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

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
open GlobalTheory GlobalTheory.AdIsom GlobalTheory.AdIsom.GlueBase
open GlobalTheory.IdemSupport (cP)
variable {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]

theorem GlobalTheory.AdIsom.GlueBase.idem_smul_smul {e : A} (he : e * e = e) (x : M) : e • e • x = e • x := by sorry
