-- Prove2me | Theorems.hex_b0.hex_e5.Thm_GlobalTheory_Dieu_isIso_of_isIso_dualHom
-- name    : GlobalTheory.Dieu.isIso_of_isIso_dualHom
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T03:13:22.505311+00:00
-- url     : https://prove2.me/theorems/b0e5a970-ea60-56f3-a8c3-45089d5c1294
-- title:
--   Dieu: is Iso of is Iso dual Hom
-- statement:
--   The Dieu construction uses the is Iso of is Iso dual Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIsoIsogenyOmegaAndDualSurjective.lean#L76-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIsoIsogenyOmegaAndDualSurjective.lean#L76-L83

import Mathlib
import Definitions.hex_37.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RedSurjective
import Definitions.hex_89.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerEqRangeOfRangeEqKer
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_f9.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppSurjectiveOfOmegaMapSurjectiveConnectedStatement
import Definitions.hex_4e.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivisibleGroupIsogenyBasicPropertiesStatement
import Definitions.hex_85.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BialgHomSurjectiveIffFinrankKernelQuotientEqOneStatement
import Definitions.hex_5c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsConnIsEtSplittingStatement
import Definitions.hex_21.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualIsConnOfIsEtPDivGroupStatement
import Definitions.hex_60.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomEqZeroOfIsConnOfIsEtStatement
import Definitions.hex_63.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoIsogenyOmegaAndDualSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Dieu
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Dieu
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]

theorem GlobalTheory.Dieu.isIso_of_isIso_dualHom {G H : PDivGroup p k} (f : G ⟶ H) (h : IsIso (dualHom G H f)) :
    IsIso f := by sorry
