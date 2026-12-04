-- Prove2me | Theorems.hex_92.hex_c4.Thm_GlobalTheory_SchurExt_fst_idemS
-- name    : GlobalTheory.SchurExt.fst_idemS
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T05:30:59.423325+00:00
-- url     : https://prove2.me/theorems/92c442a5-9850-526a-a132-389d60038970
-- title:
--   Schur Ext: fst idem S
-- statement:
--   The Schur Ext construction uses the fst idem S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdelicGLProjectionsOnSupportedAtPlaces.lean#L12-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdelicGLProjectionsOnSupportedAtPlaces.lean#L12-L12

import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
import Definitions.hex_87.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicGLProjectionsOnSupportedAtPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.SchurExt
open scoped ContDiff Topology
noncomputable section
open GlobalTheory GlobalTheory.SchurExt
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.SchurExt.fst_idemS (S : Finset (HeightOneSpectrum (𝓞 E))) : (idemS S : Ad E).1 = 1 := by sorry
