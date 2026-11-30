-- Prove2me | Theorems.hex_a2.hex_1e.Thm_P2M_GlobalTheory_CrisPerFix__B_algebraMap_52ae998273ed
-- name    : P2M_GlobalTheory_CrisPerFix__B_algebraMap_52ae998273ed
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T23:36:24.827259+00:00
-- url     : https://prove2.me/theorems/a21e28bf-5a81-585d-8859-737143dc4b41
-- title:
--   P2 M Global Theory Cris Per Fix  B algebra Map 52ae998273ed: P2 M Global Theory Cris Per Fix  B algebra Map 52ae998273ed
-- statement:
--   The P2 M Global Theory Cris Per Fix  B algebra Map 52ae998273ed construction uses the P2 M Global Theory Cris Per Fix  B algebra Map 52ae998273ed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemUnramifiedOfFrobeniusIterateFixedFil.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemUnramifiedOfFrobeniusIterateFixedFil.lean#L25-L28

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_aa.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemUnramifiedOfFrobeniusIterateFixedFil
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
noncomputable section
open GlobalTheory GlobalTheory.CrisPerFix
variable {l : ℕ} [Fact l.Prime]

theorem P2M_GlobalTheory_CrisPerFix__B_algebraMap_52ae998273ed (P : LocPrime l) (K : FinExt l) (a : ↥(K0 K)) :
    P.ιB (algebraMap ↥(K0 K) P.R.B a) = algebraMap ↥(K0 K) P.R.BdR a := by sorry

alias «GlobalTheory».«CrisPerFix».«ιB_algebraMap» := P2M_GlobalTheory_CrisPerFix__B_algebraMap_52ae998273ed
