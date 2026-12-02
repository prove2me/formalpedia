-- Prove2me | Theorems.hex_89.hex_6d.Thm_P2M_LateralTheory_E_TruncationInclusionIso__T_nat_d516d2a0fb70
-- name    : P2M_LateralTheory_E_TruncationInclusionIso__T_nat_d516d2a0fb70
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T16:04:08.268187+00:00
-- url     : https://prove2.me/theorems/896d2829-42e0-55ac-a355-d12cfdeb688e
-- title:
--   P2 M Lateral Theory E Truncation Inclusion Iso  T nat d516d2a0fb70: P2 M Lateral Theory E Truncation Inclusion Iso  T nat d516d2a0fb70
-- statement:
--   The P2 M Lateral Theory E Truncation Inclusion Iso  T nat d516d2a0fb70 construction uses the P2 M Lateral Theory E Truncation Inclusion Iso  T nat d516d2a0fb70 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/Truncation.lean#L66-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/Truncation.lean#L66-L74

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

theorem P2M_LateralTheory_E_TruncationInclusionIso__T_nat_d516d2a0fb70 {K L : CochainComplex C ℤ} (f : K ⟶ L) (a : ℤ) : sTMap f a ≫ ιT L a = ιT K a ≫ f := by sorry

alias «LateralTheory».«E».«TruncationInclusionIso».«ιT_nat» := P2M_LateralTheory_E_TruncationInclusionIso__T_nat_d516d2a0fb70
