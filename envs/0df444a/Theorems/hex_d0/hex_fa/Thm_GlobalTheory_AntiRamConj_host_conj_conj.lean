-- Prove2me | Theorems.hex_d0.hex_fa.Thm_GlobalTheory_AntiRamConj_host_conj_conj
-- name    : GlobalTheory.AntiRamConj.host_conj_conj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T18:09:15.452688+00:00
-- url     : https://prove2.me/theorems/d0fa19c0-c5fd-5e17-85fd-6419131cbc12
-- title:
--   Anti Ram Conj: host conj conj
-- statement:
--   The Anti Ram Conj construction uses the host conj conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CcSymmAlgebraMapHost.lean#L55-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CcSymmAlgebraMapHost.lean#L55-L59

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_af.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CcSymmAlgebraMapHost
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open scoped Pointwise
open GlobalTheory GlobalTheory.AntiRamConj

theorem GlobalTheory.AntiRamConj.host_conj_conj (D : D7) (x : D.host.E) : D.host.conj (D.host.conj x) = x := by sorry
