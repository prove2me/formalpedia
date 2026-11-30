-- Prove2me | Theorems.hex_c4.hex_66.Thm_GlobalTheory_EtaleExact_sep_WCb
-- name    : GlobalTheory.EtaleExact.sep_WCb
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T18:42:16.253099+00:00
-- url     : https://prove2.me/theorems/c46602f2-b654-51cb-bd11-c1c71447b349
-- title:
--   Etale Exact: sep WCb
-- statement:
--   The Etale Exact construction uses the sep WCb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqTopOfSpanImage.lean#L403-L407
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqTopOfSpanImage.lean#L403-L407

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_fd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqTopOfSpanImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.EtaleExact
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.EtaleExact.sep_WCb (x : WCb l) (hx : ∀ k : ℕ, (l : WCb l) ^ k ∣ x) : x = 0 := by sorry
