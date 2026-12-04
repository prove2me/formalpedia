-- Prove2me | Theorems.hex_4a.hex_32.Thm_GlobalTheory_GKCoh_Tests_tempered_rank_one
-- name    : GlobalTheory.GKCoh.Tests.tempered_rank_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T09:07:47.860158+00:00
-- url     : https://prove2.me/theorems/4a32bb3f-e3e5-5fe7-a668-ff2e406338db
-- title:
--   Tests: tempered rank one
-- statement:
--   The Tests construction uses the tempered rank one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisGeometry₂/NotIsTemperedGLDetRepTwo.lean#L114-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisGeometry₂/NotIsTemperedGLDetRepTwo.lean#L114-L133

import Mathlib
import Definitions.hex_02.hex_fe.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__IsTemperedGLOfIsUnitaryLSeg_b0b08df836882280
import Definitions.hex_01.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivContraOfChar
import Definitions.hex_c8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEquivDetCharacterOfIrreducibleRankLeOne
import Definitions.hex_e3.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsUnitaryOfIsCsd
import Definitions.hex_cd.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__NotIsComplementaryProductAbsPow_fc185338c5a132da
import Definitions.hex_e3.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SubsingletonRankZero
import Definitions.hex_8a.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__NotIsTemperedGLDetRepTwo_09eadfe22f830d76
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.GKCoh GlobalTheory.GKCoh.Tests
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil
open scoped TensorProduct

theorem GlobalTheory.GKCoh.Tests.tempered_rank_one (L : Type) [Field L] [NumberField L] [IsCMField L] (π : CuspSub L 1) (hπ : π.IsCsd)
    (y : HeightOneSpectrum (𝓞 L)) (σ : SmIrr (GL (Fin 1) (y.adicCompletion L))) (h : π.IsLocComp y σ) :
    LocGL.IsTemperedGL σ.ρ := by sorry
