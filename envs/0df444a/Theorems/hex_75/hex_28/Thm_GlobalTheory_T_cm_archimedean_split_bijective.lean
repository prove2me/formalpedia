-- Prove2me | Theorems.hex_75.hex_28.Thm_GlobalTheory_T_cm_archimedean_split_bijective
-- name    : GlobalTheory.T.cm_archimedean_split_bijective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:41:53.665616+00:00
-- url     : https://prove2.me/theorems/7528d6bd-78fe-5dd1-8662-2008a022e7fe
-- title:
--   T: cm archimedean split bijective
-- statement:
--   The T construction uses the cm archimedean split bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmArchimedeanSplitBijectiveStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmArchimedeanSplitBijectiveStatement.lean#L11-L12

import Mathlib
import Definitions.hex_4f.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmArchimedeanSplitBijective
import Mathlib
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombineApply
import Definitions.hex_f0.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchPartFinIncl
import Definitions.hex_59.hex_27.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAdeleRingTensorEquivInfiniteProdFinite
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OfInfProjInfMulOfFinProjFin
import Definitions.hex_0f.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmArchimedeanSplitBijectiveStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Matrix TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cm_archimedean_split_bijective : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (τ : ∀ w : InfinitePlace F, EmbOver E w), IsCMExt F E σ → Function.Bijective (GlobalTheory.ArchFinSplit.splitHom τ) := by sorry
