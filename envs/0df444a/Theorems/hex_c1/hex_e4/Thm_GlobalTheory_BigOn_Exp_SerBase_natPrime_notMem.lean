-- Prove2me | Theorems.hex_c1.hex_e4.Thm_GlobalTheory_BigOn_Exp_SerBase_natPrime_notMem
-- name    : GlobalTheory.BigOn.Exp.SerBase.natPrime_notMem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T11:27:40.44965+00:00
-- url     : https://prove2.me/theorems/c1e44a5f-f7e3-5621-8ec4-26e7a0b2f4d4
-- title:
--   Ser Base: nat Prime not Mem
-- statement:
--   The Ser Base construction uses the nat Prime not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OwnPrimeIsUnitAtPlace.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OwnPrimeIsUnitAtPlace.lean#L13-L18

import Mathlib
import Definitions.hex_f4.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceOfAt
import Definitions.hex_22.hex_ae.Def_Formalism_LocalToGlobal_GroupLattices_JointServices_VwResChar
import Definitions.hex_02.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OwnPrimeIsUnitAtPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.BigOn.Exp GlobalTheory.BigOn.Exp.SerBase
open NumberField IsDedekindDomain Formalism.BasicNotions
open GlobalTheory GlobalTheory.BigOn GlobalTheory.BigOn.Exp GlobalTheory.BigOn.Exp.SerBase
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

theorem GlobalTheory.BigOn.Exp.SerBase.natPrime_notMem {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) {q : ℕ} (hq : q.Prime)
    (hne : q ≠ Formalism.EigenvalueLevelCeiling.plc v) : (q : 𝓞 K) ∉ v.asIdeal := by sorry
