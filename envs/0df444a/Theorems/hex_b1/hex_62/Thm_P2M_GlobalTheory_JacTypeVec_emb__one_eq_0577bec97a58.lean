-- Prove2me | Theorems.hex_b1.hex_62.Thm_P2M_GlobalTheory_JacTypeVec_emb__one_eq_0577bec97a58
-- name    : P2M_GlobalTheory_JacTypeVec_emb__one_eq_0577bec97a58
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:53:50.607611+00:00
-- url     : https://prove2.me/theorems/b1629b0c-e7ef-5310-ab2d-8d9d5a74c895
-- title:
--   P2 M Global Theory Jac Type Vec emb  one eq 0577bec97a58: P2 M Global Theory Jac Type Vec emb  one eq 0577bec97a58
-- statement:
--   The P2 M Global Theory Jac Type Vec emb  one eq 0577bec97a58 construction uses the P2 M Global Theory Jac Type Vec emb  one eq 0577bec97a58 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TameCharacterParahoricInvariant.lean#L40-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TameCharacterParahoricInvariant.lean#L40-L47

import Mathlib
import Definitions.hex_e3.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsLiftOfMemKO
import Definitions.hex_aa.hex_46.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodIdempotentFixesOfOnlySeriesOfLabelActs
import Definitions.hex_9a.hex_61.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroInertia_36e5d1c092e6294f
import Definitions.hex_59.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JacquetModuleImageNeZeroOfBlockTypeVector
import Definitions.hex_1a.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIrreducibleSubquotient
import Definitions.hex_25.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameCharacterParahoricInvariant
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_85.hex_8c.Thm_GlobalTheory_SmGL_JacquetFiniteLength_two

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead GlobalTheory.PendOf GlobalTheory.LevelType
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.JacTypeVec
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead GlobalTheory.JacBlock GlobalTheory.JacBlockTwo ValuativeRel Matrix
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem P2M_GlobalTheory_JacTypeVec_emb__one_eq_0577bec97a58 {r t : ℕ} (g : GL (Fin r) F) :
    emb₂ F (stdSum (rfl : r + t = r + t)) (g, 1) =
      leviEmb F (two (stdSum (rfl : r + t = r + t))) (Pi.mulSingle false g : Levi F (Two (Fin r) (Fin t))) := by sorry

alias «GlobalTheory».«JacTypeVec».«emb₂_one_eq» := P2M_GlobalTheory_JacTypeVec_emb__one_eq_0577bec97a58
