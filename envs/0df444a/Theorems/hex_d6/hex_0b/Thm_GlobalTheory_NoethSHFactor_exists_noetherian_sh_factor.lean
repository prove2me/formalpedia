-- Prove2me | Theorems.hex_d6.hex_0b.Thm_GlobalTheory_NoethSHFactor_exists_noetherian_sh_factor
-- name    : GlobalTheory.NoethSHFactor.exists_noetherian_sh_factor
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T01:31:34.880937+00:00
-- url     : https://prove2.me/theorems/d60b27f1-9591-511d-9ea1-039f1f0cbb25
-- title:
--   Noeth SHFactor: exists noetherian sh factor
-- statement:
--   The Noeth SHFactor construction uses the exists noetherian sh factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNoetherianShFactor.lean#L9-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNoetherianShFactor.lean#L9-L48

import Mathlib
import Definitions.hex_c7.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalMapMul
import Definitions.hex_a2.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFactorStrictHenselisation
import Definitions.hex_08.hex_86.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIndEtaleOfEtaleOfIsIndEtale
import Definitions.hex_a3.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNoetherianShFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.EtC IsLocalRing
open GlobalTheory GlobalTheory.NoethSHFactor

theorem GlobalTheory.NoethSHFactor.exists_noetherian_sh_factor : ∀ (R A : Type) [CommRing R] [IsNoetherianRing R] [CommRing A], SH A →
    ∀ b : R →+* A, ∃ (C : Type) (_ : CommRing C), IsNoetherianRing C ∧ SH C ∧
      ∃ (f : R →+* C) (g : C →+* A), g.comp f = b := by sorry
