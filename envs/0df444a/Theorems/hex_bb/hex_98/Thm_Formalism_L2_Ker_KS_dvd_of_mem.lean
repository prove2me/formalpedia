-- Prove2me | Theorems.hex_bb.hex_98.Thm_Formalism_L2_Ker_KS_dvd_of_mem
-- name    : Formalism.L2.Ker.KS.dvd_of_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T18:17:01.109167+00:00
-- url     : https://prove2.me/theorems/bb986b66-d1be-50c5-93c1-58e18dc2a750
-- title:
--   KS: dvd of mem
-- statement:
--   The KS construction uses the dvd of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/SelfDualLatticeNorms/KapSplit.lean#L138-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/SelfDualLatticeNorms/KapSplit.lean#L138-L150

import Definitions.hex_1e.hex_5c.Def_Formalism_LocalToGlobal_KernelLattices_KerStd
import Definitions.hex_df.hex_85.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_BaseEx
import Definitions.hex_74.hex_fe.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdOK
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_92.hex_41.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_KapSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.KS
open Formalism.MainNotions Formalism.FrobeniusOrbits
variable {D : D7}

theorem Formalism.L2.Ker.KS.dvd_of_mem (Q : Ideal (𝓞 D.host.K)) (hQ : Q.IsPrime) (p : ℕ) (hp : p.Prime) (hpQ : ((p : ℕ) : 𝓞 D.host.K) ∈ Q)
    (n : ℤ) (hn : (n : 𝓞 D.host.K) ∈ Q) : (p : ℤ) ∣ n := by sorry
