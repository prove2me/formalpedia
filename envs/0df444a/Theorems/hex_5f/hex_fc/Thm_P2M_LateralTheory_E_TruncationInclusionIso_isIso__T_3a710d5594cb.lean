-- Prove2me | Theorems.hex_5f.hex_fc.Thm_P2M_LateralTheory_E_TruncationInclusionIso_isIso__T_3a710d5594cb
-- name    : P2M_LateralTheory_E_TruncationInclusionIso_isIso__T_3a710d5594cb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T16:04:07.735091+00:00
-- url     : https://prove2.me/theorems/5ffc82e7-28be-506b-97c0-6e7b73f506b3
-- title:
--   P2 M Lateral Theory E Truncation Inclusion Iso is Iso  T 3a710d5594cb: P2 M Lateral Theory E Truncation Inclusion Iso is Iso  T 3a710d5594cb
-- statement:
--   The P2 M Lateral Theory E Truncation Inclusion Iso is Iso  T 3a710d5594cb construction uses the P2 M Lateral Theory E Truncation Inclusion Iso is Iso  T 3a710d5594cb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/Truncation.lean#L60-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/Truncation.lean#L60-L61

import Definitions.hex_b8.hex_6f.Def_Development_EtaleCohomology_EtaleSheaves_TruncPf
import Definitions.hex_fc.hex_69.Def_Development_EtaleCohomology_EtaleSheaves_Truncation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.TruncationPieces LateralTheory.E.FiltPf LateralTheory.E.TruncPf
open CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.TruncationInclusionIso
variable {C : Type*} [Category C] [HasZeroMorphisms C] [HasZeroObject C]
local notation "eG" => ComplexShape.embeddingUpIntGE

theorem P2M_LateralTheory_E_TruncationInclusionIso_isIso__T_3a710d5594cb (K : CochainComplex C ℤ) {a i : ℤ} (h : a ≤ i) : IsIso ((ιT K a).f i) := by sorry

alias «LateralTheory».«E».«TruncationInclusionIso».«isIso_ιT» := P2M_LateralTheory_E_TruncationInclusionIso_isIso__T_3a710d5594cb
