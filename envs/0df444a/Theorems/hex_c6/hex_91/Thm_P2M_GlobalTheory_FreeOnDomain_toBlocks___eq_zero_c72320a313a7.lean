-- Prove2me | Theorems.hex_c6.hex_91.Thm_P2M_GlobalTheory_FreeOnDomain_toBlocks___eq_zero_c72320a313a7
-- name    : P2M_GlobalTheory_FreeOnDomain_toBlocks___eq_zero_c72320a313a7
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T01:10:06.346718+00:00
-- url     : https://prove2.me/theorems/c691cd17-fe4b-5d95-87b1-49657bcf43b9
-- title:
--   P2 M Global Theory Free On Domain to Blocks   eq zero c72320a313a7: P2 M Global Theory Free On Domain to Blocks   eq zero c72320a313a7
-- statement:
--   The P2 M Global Theory Free On Domain to Blocks   eq zero c72320a313a7 construction uses the P2 M Global Theory Free On Domain to Blocks   eq zero c72320a313a7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DomainPointStabilizerTrivial.lean#L57-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DomainPointStabilizerTrivial.lean#L57-L73

import Mathlib
import Definitions.hex_c4.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBlockOrderedSumEquivTrueIndex
import Definitions.hex_52.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PtOfFrameEqOfPointEq
import Definitions.hex_be.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDetNeZeroFirstCol
import Definitions.hex_7a.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DomainPointStabilizerTrivial
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField MeasureTheory Formalism.DegreeFormula Formalism.MJ Formalism.UG Formalism.L2.Geo
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates GlobalTheory.HodgeDomain GlobalTheory.TrueCx GlobalTheory.FlagFibre
open scoped ComplexOrder ENNReal
open GlobalTheory GlobalTheory.FreeOnDomain

theorem P2M_GlobalTheory_FreeOnDomain_toBlocks___eq_zero_c72320a313a7 {p q : ℕ} {F F' : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ} (hF : IsUnit F.det)
    (h2 : IsUnit F.toBlocks₂₂.det) (h2' : IsUnit F'.toBlocks₂₂.det) (h : moeb F' 0 = moeb F 0) :
    (F⁻¹ * F').toBlocks₁₂ = 0 := by sorry

alias «GlobalTheory».«FreeOnDomain».«toBlocks₁₂_eq_zero» := P2M_GlobalTheory_FreeOnDomain_toBlocks___eq_zero_c72320a313a7
