-- Prove2me | Theorems.hex_9e.hex_7d.Thm_P2M_GlobalTheory_Hk3_HoweFix_rho_add_int__8b7ab3e96343
-- name    : P2M_GlobalTheory_Hk3_HoweFix_rho_add_int__8b7ab3e96343
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:52:40.828691+00:00
-- url     : https://prove2.me/theorems/9e7d3605-f562-5100-80c9-dcd73407e9f2
-- title:
--   P2 M Global Theory Hk3 Howe Fix rho add int  8b7ab3e96343: P2 M Global Theory Hk3 Howe Fix rho add int  8b7ab3e96343
-- statement:
--   The P2 M Global Theory Hk3 Howe Fix rho add int  8b7ab3e96343 construction uses the P2 M Global Theory Hk3 Howe Fix rho add int  8b7ab3e96343 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeisenbergTranslateFixedIntegralUnitary.lean#L93-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeisenbergTranslateFixedIntegralUnitary.lean#L93-L98

import Mathlib
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_42.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemIntMat
import Definitions.hex_95.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeModelVacuumTranslateClassesIndependentStatement
import Definitions.hex_0f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeisenbergTranslateFixedIntegralUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.HoweFix
open Formalism.UG GlobalTheory.Hk3.HoweDuality
variable {L : Type} [Field L] [CharZero L] [Valued L (WithZero (Multiplicative ℤ))] [CompleteSpace L] {ϖ : L}
    {σ : L →+* L} {q : ℕ} {δ : L} {n n' : ℕ} {JS : GL (Fin n) L} {JT : GL (Fin n') L} {ψ : AddChar L ℂ} {M : Type}
    [AddCommGroup M] [Module ℂ M] {ρ : Matrix (Fin n') (Fin n) L → Module.End ℂ M}
    {ω : UJ σ (JS : Matrix (Fin n) (Fin n) L) × UJ σ (JT : Matrix (Fin n') (Fin n') L) →* Module.End ℂ M}

theorem P2M_GlobalTheory_Hk3_HoweFix_rho_add_int__8b7ab3e96343 (hP : GlobalTheory.Hk3.LocPair ϖ σ q δ JS JT ψ ρ ω) {s : M} (hs : GlobalTheory.Hk3.LocVac ρ s)
    (x u : Matrix (Fin n') (Fin n) L) (hu : u ∈ intMat L n' n) : ∃ c : ℂ, c ≠ 0 ∧ ρ (x + u) s = c • ρ x s := by sorry

alias «GlobalTheory».«Hk3».«HoweFix».«rho_add_int'» := P2M_GlobalTheory_Hk3_HoweFix_rho_add_int__8b7ab3e96343
