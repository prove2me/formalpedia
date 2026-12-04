-- Prove2me | Theorems.hex_9e.hex_bd.Thm_GlobalTheory_UnipVol_natCast_notMem
-- name    : GlobalTheory.UnipVol.natCast_notMem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:06:20.263306+00:00
-- url     : https://prove2.me/theorems/9ebd2921-5f90-579c-999a-6a721a504613
-- title:
--   Unip Vol: nat Cast not Mem
-- statement:
--   The Unip Vol construction uses the nat Cast not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnipotentLevelNilpotent.lean#L234-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnipotentLevelNilpotent.lean#L234-L242

import Mathlib
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_8b.hex_f6.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepDataRec
import Definitions.hex_e8.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NatCastMemOfPrimeDvdAbsNorm
import Definitions.hex_84.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnipotentLevelNilpotent
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.L2.DIV Classical
open GlobalTheory GlobalTheory.UnipVol
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem GlobalTheory.UnipVol.natCast_notMem {P : HeightOneSpectrum (𝓞 E)} {p m : ℕ} (hpP : (p : 𝓞 E) ∈ P.asIdeal) (hm : m.Coprime p) :
    (m : 𝓞 E) ∉ P.asIdeal := by sorry
