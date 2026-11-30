-- Prove2me | Theorems.hex_d8.hex_36.Thm_GlobalTheory_CommutatorCharacter_kap_add_nsmul
-- name    : GlobalTheory.CommutatorCharacter.kap_add_nsmul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:55:55.286386+00:00
-- url     : https://prove2.me/theorems/d8361293-5d57-5931-a375-34acdc367168
-- title:
--   Commutator Character: kap add nsmul
-- statement:
--   The Commutator Character construction uses the kap add nsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsContinuousCharacter.lean#L21-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsContinuousCharacter.lean#L21-L27

import Mathlib
import Definitions.hex_4d.hex_96.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_JetMomTA
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Definitions.hex_53.hex_0f.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ParabolicPointMembership
import Definitions.hex_7c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsTraceNorm
import Definitions.hex_64.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsContinuousCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.ParabolicPointMembership
open GlobalTheory GlobalTheory.CommutatorCharacter
variable {D : D7} {N N' : ℕ}

theorem GlobalTheory.CommutatorCharacter.kap_add_nsmul (T : Tor D) {Λ : AddSubgroup (VC D N N')} (hI : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO.HfInt T Λ) (k : ℕ)
    (u : VC D N N') {w x : VC D N N'} (hw : w ∈ Λ) (hx : k • x ∈ Λ) : kap D T (u + k • w) x = kap D T u x := by sorry
