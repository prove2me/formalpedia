-- Prove2me | Theorems.hex_4a.hex_21.Thm_P2M_GlobalTheory_CompanionTheory_UGeo_toMK_unitary__8c905425e964
-- name    : P2M_GlobalTheory_CompanionTheory_UGeo_toMK_unitary__8c905425e964
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T07:42:56.386898+00:00
-- url     : https://prove2.me/theorems/4a21dc1a-755f-4e53-b448-ca03d2d102b9
-- title:
--   P2 M Global Theory Companion Theory UGeo to MK unitary  8c905425e964: P2 M Global Theory Companion Theory UGeo to MK unitary  8c905425e964
-- statement:
--   The P2 M Global Theory Companion Theory UGeo to MK unitary  8c905425e964 construction uses the P2 M Global Theory Companion Theory UGeo to MK unitary  8c905425e964 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/GeometricStatement.lean#L73-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/GeometricStatement.lean#L73-L74

import Mathlib
import Definitions.hex_99.hex_3f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HsConjTranspose
import Definitions.hex_f1.hex_c7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_IwasawaParabolicCompactFactorizationStatement
import Definitions.hex_59.hex_68.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_UnitaryMaximalCompactIsCompactStatement
import Definitions.hex_f0.hex_86.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HilbertSchmidtProjectionBoundStatement
import Definitions.hex_2a.hex_71.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ExistsGradedMatrixEigenBoundStatement
import Definitions.hex_da.hex_e3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_InverseGramEigenvaluesSumHsStatement
import Definitions.hex_ad.hex_b5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_EigenvalueGapExistsStatement
import Definitions.hex_83.hex_0a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FiniteNetOfGradedProjectionsStatement
import Definitions.hex_b1.hex_f8.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_GeometricStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped Pointwise
open CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.L ReciprocityTheory.ChartRestriction.DS GlobalTheory.CompanionTheory.PSubFlag
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UGeo
variable {n : ℕ} {ε : Fin n → Bool} {A : Matrix (Fin n) (Fin n) ℂ}
local notation "hs" => Formalism.REAL.hs

theorem P2M_GlobalTheory_CompanionTheory_UGeo_toMK_unitary__8c905425e964 (k : S7.KG ε) : (S7.toMK k)ᴴ * S7.toMK k = 1 := by sorry

alias «GlobalTheory».«CompanionTheory».«UGeo».«toMK_unitary'» := P2M_GlobalTheory_CompanionTheory_UGeo_toMK_unitary__8c905425e964
