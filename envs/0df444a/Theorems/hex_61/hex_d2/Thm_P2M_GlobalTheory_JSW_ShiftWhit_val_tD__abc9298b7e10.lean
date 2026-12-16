-- Prove2me | Theorems.hex_61.hex_d2.Thm_P2M_GlobalTheory_JSW_ShiftWhit_val_tD__abc9298b7e10
-- name    : P2M_GlobalTheory_JSW_ShiftWhit_val_tD__abc9298b7e10
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:22:37.230499+00:00
-- url     : https://prove2.me/theorems/61d2687d-1b35-5a7f-b5f3-f86f2993ee7a
-- title:
--   P2 M Global Theory JSW Shift Whit val t D  abc9298b7e10: P2 M Global Theory JSW Shift Whit val t D  abc9298b7e10
-- statement:
--   The P2 M Global Theory JSW Shift Whit val t D  abc9298b7e10 construction uses the P2 M Global Theory JSW Shift Whit val t D  abc9298b7e10 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SphericalWhittakerDiagonalShiftRamifiedCharacter.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SphericalWhittakerDiagonalShiftRamifiedCharacter.lean#L15-L16

import Mathlib
import Definitions.hex_1a.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CondExpEqZeroOfNotMem
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_36.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnrOutside
import Definitions.hex_62.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhitMulLocGLDiagPowOfFixed
import Definitions.hex_f2.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhittakerEqZeroOfNotAntitoneStatement
import Definitions.hex_5b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SphericalWhittakerDiagonalShiftRamifiedCharacter
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep Formalism.UG GlobalTheory.LFun
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.ShiftWhit
open GlobalTheory.IwaCell
variable {k : Type} [Field k] {n : ℕ}

theorem P2M_GlobalTheory_JSW_ShiftWhit_val_tD__abc9298b7e10 (ϖ : kˣ) (a : Fin n → ℤ) : (tD ϖ a).val = Matrix.diagonal fun i => ((ϖ ^ a i : kˣ) : k) := by sorry

alias «GlobalTheory».«JSW».«ShiftWhit».«val_tD'» := P2M_GlobalTheory_JSW_ShiftWhit_val_tD__abc9298b7e10
