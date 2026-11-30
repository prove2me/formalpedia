-- Prove2me | Theorems.hex_58.hex_23.Thm_GlobalTheory_LocalLatticeBound_abs_int_mul_le
-- name    : GlobalTheory.LocalLatticeBound.abs_int_mul_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:09:59.916603+00:00
-- url     : https://prove2.me/theorems/58232176-23e3-5c80-9134-1d3ea72fa29e
-- title:
--   Local Lattice Bound: abs int mul le
-- statement:
--   The Local Lattice Bound construction uses the abs int mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsBoundLatLoc.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsBoundLatLoc.lean#L20-L22

import Mathlib
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_53.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsBoundLatLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LocalLatticeBound
open scoped TensorProduct NNReal
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.LocalLatticeBound.abs_int_mul_le (v : HeightOneSpectrum (𝓞 F)) {C : ℝ≥0} {c y : Fv F v ⊗[F] E} (hc : c ∈ intLoc F E v)
    (h : absFin F v y ≤ C) : absFin F v (c * y) ≤ C := by sorry
