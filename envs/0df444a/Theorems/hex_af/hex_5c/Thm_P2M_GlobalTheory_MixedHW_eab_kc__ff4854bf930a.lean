-- Prove2me | Theorems.hex_af.hex_5c.Thm_P2M_GlobalTheory_MixedHW_eab_kc__ff4854bf930a
-- name    : P2M_GlobalTheory_MixedHW_eab_kc__ff4854bf930a
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:47:04.827817+00:00
-- url     : https://prove2.me/theorems/af5cf329-e2c6-513c-b71e-a53b5a13b0f5
-- title:
--   P2 M Global Theory Mixed HW eab kc  ff4854bf930a: P2 M Global Theory Mixed HW eab kc  ff4854bf930a
-- statement:
--   The P2 M Global Theory Mixed HW eab kc  ff4854bf930a construction uses the P2 M Global Theory Mixed HW eab kc  ff4854bf930a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CapelliHighestWeightVanishing.lean#L47-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CapelliHighestWeightVanishing.lean#L47-L50

import Mathlib
import Definitions.hex_b9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EabIsKCInr
import Definitions.hex_d7.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapelliHighestWeightVanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.CompactHarm
open GlobalTheory GlobalTheory.MixedHW
variable {P Q R S : ℕ}

theorem P2M_GlobalTheory_MixedHW_eab_kc__ff4854bf930a (a b : Fin Q) : IsKC (Eab (.inr a) (.inr b) : Mat P Q) := by sorry

alias «GlobalTheory».«MixedHW».«eab_kc'» := P2M_GlobalTheory_MixedHW_eab_kc__ff4854bf930a
