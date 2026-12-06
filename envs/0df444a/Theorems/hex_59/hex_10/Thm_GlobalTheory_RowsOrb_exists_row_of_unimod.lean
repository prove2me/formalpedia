-- Prove2me | Theorems.hex_59.hex_10.Thm_GlobalTheory_RowsOrb_exists_row_of_unimod
-- name    : GlobalTheory.RowsOrb.exists_row_of_unimod
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:44:50.056575+00:00
-- url     : https://prove2.me/theorems/5910b8bf-9c9e-5e94-9456-f5d59395c534
-- title:
--   Rows Orb: exists row of unimod
-- statement:
--   The Rows Orb construction uses the exists row of unimod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsRowOfUnimodularLatticePrimitiveVector.lean#L13-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsRowOfUnimodularLatticePrimitiveVector.lean#L13-L44

import Mathlib
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HbApply
import Definitions.hex_35.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlueIsLatticeUnimodular
import Definitions.hex_bb.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemGenusOfIsUnimodular
import Definitions.hex_fd.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PartsOfLat
import Definitions.hex_e6.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsGzLmap
import Definitions.hex_5e.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRowOfUnimodularLatticePrimitiveVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.RowsOrb.exists_row_of_unimod : ∀ (D : D7) (large₂ : SizeData₂ D) (X : HidaSetting D) (Y : Full X) (u : D.what₂.Word), GlobalTheory.TypeAsm.Std D large₂ → ∀ L : Submodule (𝓞 D.host.E) (GlobalTheory.RowsOrb.Wb X), Submodule.IsLattice D.host.E L → Formalism.HermitianLatticesTheory.IsUnimodular (GlobalTheory.RowsOrb.hb X) L → (∀ t : D.host.E, t • GlobalTheory.RowsOrb.zb X u ∈ L ↔ t ∈ (1 : Submodule (𝓞 D.host.E) D.host.E)) → ∃ Λ ∈ Y.what₂ u, ∃ g : GlobalTheory.RowsOrb.Gz X u, g • GlobalTheory.RowsOrb.Lmap X u Λ = L := by sorry
