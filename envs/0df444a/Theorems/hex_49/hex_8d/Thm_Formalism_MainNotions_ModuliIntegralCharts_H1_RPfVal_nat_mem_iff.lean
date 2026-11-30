-- Prove2me | Theorems.hex_49.hex_8d.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_RPfVal_nat_mem_iff
-- name    : Formalism.MainNotions.ModuliIntegralCharts.H1.RPfVal.nat_mem_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:00:28.09508+00:00
-- url     : https://prove2.me/theorems/498df77a-4211-5dcb-9c3a-25d7c2794b65
-- title:
--   RPf Val: nat mem iff
-- statement:
--   The RPf Val construction uses the nat mem iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/RPfVal.lean#L60-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/RPfVal.lean#L60-L67

import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_78.hex_08.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_RStatement
import Definitions.hex_82.hex_6b.Def_Formalism_LocalToGlobal_ProjectiveLattices_CrudeVal
import Definitions.hex_e7.hex_49.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_RPfVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.RPfVal
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Pj.Crude Formalism.MainNotions.ModuliIntegralCharts.H1
variable {K : Type} [Field K] [NumberField K] (la : HeightOneSpectrum (𝓞 K))

theorem Formalism.MainNotions.ModuliIntegralCharts.H1.RPfVal.nat_mem_iff (n : ℕ) : ((n : ℕ) : 𝓞 K) ∈ la.asIdeal ↔ resCharOf la ∣ n := by sorry
