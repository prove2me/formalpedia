-- Prove2me | Theorems.hex_97.hex_9b.Thm_P2M_GlobalTheory_LocIota_tied__B_algebraMap_Kur_e8f57cf3ba32
-- name    : P2M_GlobalTheory_LocIota_tied__B_algebraMap_Kur_e8f57cf3ba32
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T22:50:22.654844+00:00
-- url     : https://prove2.me/theorems/979b765d-1800-55a9-9d40-4d3d3ac27de9
-- title:
--   P2 M Global Theory Loc Iota tied  B algebra Map Kur e8f57cf3ba32: P2 M Global Theory Loc Iota tied  B algebra Map Kur e8f57cf3ba32
-- statement:
--   The P2 M Global Theory Loc Iota tied  B algebra Map Kur e8f57cf3ba32 construction uses the P2 M Global Theory Loc Iota tied  B algebra Map Kur e8f57cf3ba32 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ImportsBisExtra.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ImportsBisExtra.lean#L20-L23

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_5b.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsBisExtra
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct
open GlobalTheory GlobalTheory.LocIota

theorem P2M_GlobalTheory_LocIota_tied__B_algebraMap_Kur_e8f57cf3ba32 : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P),
    LocTied l P AI → ∀ c : ↥(MaximalUnramifiedExtension l),
      P.ιB (algebraMap ↥(MaximalUnramifiedExtension l) P.R.B c) = algebraMap (Om l) P.R.BdR (c : Om l) := by sorry

alias «GlobalTheory».«LocIota».«tied_ιB_algebraMap_Kur» := P2M_GlobalTheory_LocIota_tied__B_algebraMap_Kur_e8f57cf3ba32
