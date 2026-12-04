-- Prove2me | Theorems.hex_a9.hex_53.Thm_GlobalTheory_AdIsom_BaseVec_inCmp_idem
-- name    : GlobalTheory.AdIsom.BaseVec.inCmp_idem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:56:41.056031+00:00
-- url     : https://prove2.me/theorems/a9538e95-53a7-5386-b64f-0dca0dc07565
-- title:
--   Base Vec: in Cmp idem
-- statement:
--   The Base Vec construction uses the in Cmp idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsIsAdelicGlueVectorOfGlueBaseData.lean#L102-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsIsAdelicGlueVectorOfGlueBaseData.lean#L102-L103

import Mathlib
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_19.hex_44.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsAdelicGlueVectorOfGlueBaseData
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

theorem GlobalTheory.AdIsom.BaseVec.inCmp_idem {n : ℕ} {Λ : Submodule (𝓞 D.host.E) (Fin n → D.host.E)} (Q : Pl D.host.E) {y : Fin n → EAf D}
    (hy : y ∈ hat Λ) : InCmp (idem Q) Λ (idem Q • y) := by sorry
