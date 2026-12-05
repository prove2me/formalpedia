-- Prove2me | Theorems.hex_73.hex_39.Thm_GlobalTheory_TateDualFil_extRep_tmul
-- name    : GlobalTheory.TateDualFil.extRep_tmul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:41:05.472345+00:00
-- url     : https://prove2.me/theorems/733966ba-bd58-52ee-90d7-4c482ed03877
-- title:
--   Tate Dual Fil: ext Rep tmul
-- statement:
--   The Tate Dual Fil construction uses the ext Rep tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TateDualDeRhamAndFilZeroDimAll.lean#L28-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TateDualDeRhamAndFilZeroDimAll.lean#L28-L29

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_dc.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankPeriodFunctorCoeffBaseChangeStatement
import Definitions.hex_b2.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinExtEmbeddingSplitting
import Definitions.hex_23.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisRepresentationHomFiniteDimensional
import Definitions.hex_66.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankSplit
import Definitions.hex_3e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqOfExhaustive
import Definitions.hex_5b.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateDualDeRhamAndFilZeroDimAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open GlobalTheory GlobalTheory.TateDualFil
variable {G : Type} [Group G] {LL : Type} [Field LL] (L : Type) [Field L] [Algebra LL L]
  {V : Type} [AddCommGroup V] [Module LL V] {V' : Type} [AddCommGroup V'] [Module LL V']

theorem GlobalTheory.TateDualFil.extRep_tmul (ρ : Representation LL G V) (g : G) (a : L) (x : V) :
    extRep L ρ g (a ⊗ₜ[LL] x) = a ⊗ₜ[LL] ρ g x := by sorry
