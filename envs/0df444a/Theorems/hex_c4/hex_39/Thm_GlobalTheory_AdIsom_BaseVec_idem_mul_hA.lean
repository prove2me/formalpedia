-- Prove2me | Theorems.hex_c4.hex_39.Thm_GlobalTheory_AdIsom_BaseVec_idem_mul_hA
-- name    : GlobalTheory.AdIsom.BaseVec.idem_mul_hA
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:56:44.202488+00:00
-- url     : https://prove2.me/theorems/c4397594-bcf4-5599-b948-75493aba6951
-- title:
--   Base Vec: idem mul h A
-- statement:
--   The Base Vec construction uses the idem mul h A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsIsAdelicGlueVectorOfGlueBaseData.lean#L98-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsIsAdelicGlueVectorOfGlueBaseData.lean#L98-L100

import Mathlib
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_19.hex_44.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsAdelicGlueVectorOfGlueBaseData
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Matrix
open Formalism.L2.DIV (Pl)
open Formalism.IndefR.Lev (EAf)
open Formalism.IndefR.Datum (IsSelfDualC)
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents GlobalTheory.AdIsom
open GlobalTheory.StdFrames hiding OA
open GlobalTheory.IdemSupport (cP)
open GlobalTheory GlobalTheory.AdIsom GlobalTheory.AdIsom.BaseVec
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.AdIsom.BaseVec.idem_mul_hA (X : HSp D) (Q : Pl D.host.E) (x y : Fin X.rank → EAf D) :
    idem Q * hA X x y = hA X x (idem (cP Q) • y) := by sorry
