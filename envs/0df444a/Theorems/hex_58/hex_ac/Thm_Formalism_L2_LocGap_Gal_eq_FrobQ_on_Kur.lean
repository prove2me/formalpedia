-- Prove2me | Theorems.hex_58.hex_ac.Thm_Formalism_L2_LocGap_Gal_eq_FrobQ_on_Kur
-- name    : Formalism.L2.LocGap.Gal.eq_FrobQ_on_Kur
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:52:53.411038+00:00
-- url     : https://prove2.me/theorems/58accfe5-f72d-4f94-acbc-02c68b3b701a
-- title:
--   Gal: eq Frob Q on Kur
-- statement:
--   The Gal construction uses the eq Frob Q on Kur property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/FiniteDimensionalQ0.lean#L167-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/FiniteDimensionalQ0.lean#L167-L176

import Mathlib
import Definitions.hex_8c.hex_91.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_NormLeOneIffIsIntegral
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_4e.hex_d9.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_FiniteDimensionalQ0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.LocGap Formalism.L2.LocGap.Gal
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.DiscreteGroups
variable {l : ℕ} [Fact l.Prime]

theorem Formalism.L2.LocGap.Gal.eq_FrobQ_on_Kur (g : GQ l) (hg : ∀ x ∈ MaximalUnramifiedExtension l, ‖x‖ ≤ 1 → ‖g x - x ^ l‖ < 1) {x : Om l}
    (hx : x ∈ MaximalUnramifiedExtension l) : g x = FrobQ l x := by sorry
