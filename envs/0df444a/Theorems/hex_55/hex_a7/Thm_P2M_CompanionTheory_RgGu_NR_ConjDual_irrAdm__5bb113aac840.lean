-- Prove2me | Theorems.hex_55.hex_a7.Thm_P2M_CompanionTheory_RgGu_NR_ConjDual_irrAdm__5bb113aac840
-- name    : P2M_CompanionTheory_RgGu_NR_ConjDual_irrAdm__5bb113aac840
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:00:57.698058+00:00
-- url     : https://prove2.me/theorems/55a7e198-2e33-5fcf-811a-2e883f7012da
-- title:
--   P2 M Companion Theory Rg Gu NR Conj Dual irr Adm  5bb113aac840: P2 M Companion Theory Rg Gu NR Conj Dual irr Adm  5bb113aac840
-- statement:
--   The P2 M Companion Theory Rg Gu NR Conj Dual irr Adm  5bb113aac840 construction uses the P2 M Companion Theory Rg Gu NR Conj Dual irr Adm  5bb113aac840 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/GeneralUnitaryRepresentations/ArchimedeanJacquetSegments/ConjDual.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/GeneralUnitaryRepresentations/ArchimedeanJacquetSegments/ConjDual.lean#L16-L17

import Definitions.hex_fd.hex_c4.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_Complementary
import Mathlib
import Definitions.hex_2e.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualClassTwistNeg
import Definitions.hex_6b.hex_1d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_GlobalTheory_BernsteinZelevinskyFiniteness
import Definitions.hex_9a.hex_49.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_ConjDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil
open CompanionTheory CompanionTheory.RgGu CompanionTheory.RgGu.NR
open CompanionTheory.RgGu.NR.ConjDual
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_CompanionTheory_RgGu_NR_ConjDual_irrAdm__5bb113aac840 : GlobalTheory.Published.IrreducibleAdmissibleGL := by sorry

alias «CompanionTheory».«RgGu».«NR».«ConjDual».«irrAdm'» := P2M_CompanionTheory_RgGu_NR_ConjDual_irrAdm__5bb113aac840
