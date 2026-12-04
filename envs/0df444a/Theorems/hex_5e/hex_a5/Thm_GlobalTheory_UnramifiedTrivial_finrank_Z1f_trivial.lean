-- Prove2me | Theorems.hex_5e.hex_a5.Thm_GlobalTheory_UnramifiedTrivial_finrank_Z1f_trivial
-- name    : GlobalTheory.UnramifiedTrivial.finrank_Z1f_trivial
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:53:18.889261+00:00
-- url     : https://prove2.me/theorems/5ea557fe-b8a1-5c9a-b229-8b18e526837b
-- title:
--   Unramified Trivial: finrank Z1f trivial
-- statement:
--   The Unramified Trivial construction uses the finrank Z1f trivial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnramifiedTrivialLocal.lean#L62-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnramifiedTrivialLocal.lean#L62-L73

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_f5.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormSubLtOneOfFix
import Definitions.hex_6c.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUnramifiedCharacter
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_9f.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrystallineIffMemH1f
import Definitions.hex_7f.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankH1fDeRhamStatement
import Definitions.hex_a4.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedTrivialLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open GlobalTheory GlobalTheory.UnramifiedTrivial

theorem GlobalTheory.UnramifiedTrivial.finrank_Z1f_trivial {l : ℕ} [Fact l.Prime] (P : LocPrime l) (K LL : FinExt l) :
    finrank ↥LL.1 ↥(finiteCocycles (P.PD K) (1 : Representation ↥LL.1 ↥(GK K) ↥LL.1)) =
      finrank ↥LL.1 (FiniteCohomology (P.PD K) (1 : Representation ↥LL.1 ↥(GK K) ↥LL.1)) := by sorry
