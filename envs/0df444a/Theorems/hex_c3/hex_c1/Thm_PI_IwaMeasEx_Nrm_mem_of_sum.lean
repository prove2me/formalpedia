-- Prove2me | Theorems.hex_c3.hex_c1.Thm_PI_IwaMeasEx_Nrm_mem_of_sum
-- name    : PI.IwaMeasEx.Nrm.mem_of_sum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:45:17.63872+00:00
-- url     : https://prove2.me/theorems/c3c1faa7-fd77-5828-9de4-9d02e2aa86c7
-- title:
--   Nrm: mem of sum
-- statement:
--   The Nrm construction uses the mem of sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/AlgebraMapIntMemIntAd.lean#L282-L345
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/AlgebraMapIntMemIntAd.lean#L282-L345

import Definitions.hex_96.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_T2SpaceFiniteAdelesExt
import Definitions.hex_d6.hex_4f.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_AdeleIntA
import Definitions.hex_6a.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_AlgebraMapIntMemIntAd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.Nrm
open NumberField IsDedekindDomain
open scoped TensorProduct nonZeroDivisors
open Formalism.MainNotions.S
open Formalism.L2.S.S7.GLOne
variable (I : AutInst)

theorem PI.IwaMeasEx.Nrm.mem_of_sum (𝔡 : FractionalIdeal (𝓞 I.E)⁰ I.E) (d : I.E) (hd : d ∈ (𝔡 : Submodule (𝓞 I.E) I.E))
    (hd0 : d ≠ 0) {k : ℕ} (c : Fin k → I.E) (hc : ∀ i, c i ∈ (𝔡 : Submodule (𝓞 I.E) I.E))
    (s : Fin k → AEf I) (hs : ∀ i, s i ∈ IntAf I.F I.E) (x : I.E)
    (hx : iE I x = ∑ i, iE I (c i) * s i) : x ∈ (𝔡 : Submodule (𝓞 I.E) I.E) := by sorry
