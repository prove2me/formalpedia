-- Prove2me | Theorems.hex_65.hex_53.Thm_LateralTheory_E_TruncationInclusionIso_Trunc_of
-- name    : LateralTheory.E.TruncationInclusionIso.Trunc_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T16:36:56.447565+00:00
-- url     : https://prove2.me/theorems/65535bbc-4c7d-5314-86e7-8dc82d465903
-- title:
--   Truncation Inclusion Iso: Trunc of
-- statement:
--   The Truncation Inclusion Iso construction uses the Trunc of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/Truncation.lean#L115-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/Truncation.lean#L115-L133

import Definitions.hex_b8.hex_6f.Def_Development_EtaleCohomology_EtaleSheaves_TruncPf
import Definitions.hex_fc.hex_69.Def_Development_EtaleCohomology_EtaleSheaves_Truncation
import Theorems.hex_93.hex_e2.Thm_LateralTheory_E_TruncPf_Trunc_of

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
variable (R : Type) [CommRing R] (F : Shv R)

theorem LateralTheory.E.TruncationInclusionIso.Trunc_of (hB : TruncBij) : LateralTheory.E.FiltPf.Trunc := by sorry
